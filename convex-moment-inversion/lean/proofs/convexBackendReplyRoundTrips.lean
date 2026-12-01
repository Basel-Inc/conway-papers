import ConwayLane.Nla.Lemmas

namespace LemmaReplyDecoderData

def readNatural (word : List Bool) : Option (ℕ × List Bool) :=
  let width := (word.takeWhile (fun bit => bit)).length
  match word.drop width with
  | false :: rest =>
    if width ≤ rest.length then
      some ((rest.take width).foldr
        (fun bit value => (if bit then 1 else 0)+2*value) 0,rest.drop width)
    else none
  | _ => none

def readInteger (word : List Bool) : Option (ℤ × List Bool) :=
  match word with
  | sign :: rest =>
    match readNatural rest with
    | some (magnitude,tail) =>
      some ((if sign then -(magnitude : ℤ) else (magnitude : ℤ)),tail)
    | none => none
  | [] => none

def readRational (word : List Bool) : Option (ℚ × List Bool) :=
  match readInteger word with
  | some (numerator,rest) =>
    match readNatural rest with
    | some (denominator,tail) =>
      if denominator = 0 then none
      else some ((numerator : ℚ)/(denominator : ℚ),tail)
    | none => none
  | none => none

def readMany {α : Type} (reader : List Bool → Option (α × List Bool))
    (count : ℕ) (word : List Bool) : Option (List α × List Bool) :=
  if count ≤ word.length then
    Nat.rec (motive := fun _ => List Bool → Option (List α × List Bool))
      (fun rest => some ([],rest))
      (fun _ previous rest =>
        match reader rest with
        | none => none
        | some (value,next) =>
          match previous next with
          | none => none
          | some (values,tail) => some (value :: values,tail)) count word
  else none

def readPacket (word : List Bool) : Option (List ℕ × List ℤ × List ℚ) := do
  let (headerCount,afterHeaderCount) ← readNatural word
  let (header,afterHeader) ← readMany readNatural headerCount afterHeaderCount
  let (integerCount,afterIntegerCount) ← readNatural afterHeader
  let (integers,afterIntegers) ← readMany readInteger integerCount afterIntegerCount
  let (rationalCount,afterRationalCount) ← readNatural afterIntegers
  let (rationals,tail) ← readMany readRational rationalCount afterRationalCount
  if tail = [] then some (header,integers,rationals) else none

def inverseReply (m : ℕ) (word : List Bool) :
    Option (Bool × Matrix (Fin m) (Fin m) ℚ) := do
  let (header,integers,rationals) ← readPacket word
  if integers = [] ∧ rationals.length = m*m then
    let matrix : Matrix (Fin m) (Fin m) ℚ := fun i j =>
      rationals.getD (i.val*m+j.val) 0
    if header = [0,m] then some (false,matrix)
    else if header = [1,m] then some (true,matrix)
    else none
  else none

def objectiveReply (q : ℕ) (word : List Bool) : Option (Fin q → ℚ) := do
  let (header,integers,rationals) ← readPacket word
  if header = [q] ∧ integers = [] ∧ rationals.length = q then
    some (fun j => rationals.getD j.val 0)
  else none

def evaluationReply (n q : ℕ) (word : List Bool) :
    Option (ℚ × (Fin q → ℚ) × (Fin n → ℚ)) := do
  let (header,integers,rationals) ← readPacket word
  if header = [q+1,n] ∧ integers = [] ∧ rationals.length = 1+q+n then
    some (rationals.getD 0 0,
      (fun j => rationals.getD (j.val+1) 0),
      (fun i => rationals.getD (q+1+i.val) 0))
  else none



end LemmaReplyDecoderData

set_option maxHeartbeats 3000000
namespace LemmaReplyDecoderData

def encNat (n : ℕ) : List Bool := List.replicate (Nat.bits n).length true ++ false :: Nat.bits n
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

lemma fold_bits (n : ℕ) :
    (Nat.bits n).foldr (fun bit value => (if bit then 1 else 0)+2*value) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn,List.foldr_cons,ih]
    cases b <;> simp [Nat.bit] <;> omega

lemma leading_true (n : ℕ) (tail : List Bool) :
    ((List.replicate n true ++ false :: tail).takeWhile (fun bit => bit)) = List.replicate n true := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ] using congrArg (List.cons true) ih

lemma natural_suffix (n : ℕ) (tail : List Bool) :
    readNatural (encNat n ++ tail) = some (n,tail) := by
  simp [readNatural,encNat,List.append_assoc,leading_true,fold_bits]

lemma integer_suffix (z : ℤ) (tail : List Bool) :
    readInteger (encInt z ++ tail) = some (z,tail) := by
  cases z <;> simp [readInteger,encInt,natural_suffix] <;> omega

lemma rational_suffix (r : ℚ) (tail : List Bool) :
    readRational (encRat r ++ tail) = some (r,tail) := by
  simp [readRational,encRat,List.append_assoc,integer_suffix,natural_suffix,Rat.den_ne_zero,Rat.num_div_den]

lemma encNat_positive (n : ℕ) : 0 < (encNat n).length := by simp [encNat]
lemma encInt_positive (z : ℤ) : 0 < (encInt z).length := by simp [encInt]
lemma encRat_positive (r : ℚ) : 0 < (encRat r).length := by
  have hi := encInt_positive r.num
  simp only [encRat,List.length_append]
  omega

def many {α : Type} (reader : List Bool → Option (α × List Bool)) (count : ℕ)
    (word : List Bool) : Option (List α × List Bool) :=
  Nat.rec (motive := fun _ => List Bool → Option (List α × List Bool))
    (fun rest => some ([],rest))
    (fun _ previous rest =>
      match reader rest with
      | none => none
      | some (value,next) =>
        match previous next with
        | none => none
        | some (values,tail) => some (value :: values,tail)) count word

lemma many_succ {α : Type} (reader : List Bool → Option (α × List Bool))
    (count : ℕ) (word : List Bool) :
    many reader (count+1) word =
      match reader word with
      | none => none
      | some (value,next) =>
        match many reader count next with
        | none => none
        | some (values,tail) => some (value :: values,tail) := rfl

lemma many_suffix {α : Type} (enc : α → List Bool)
    (reader : List Bool → Option (α × List Bool))
    (hr : ∀ a tail, reader (enc a ++ tail) = some (a,tail))
    (values : List α) (tail : List Bool) :
    many reader values.length (values.flatMap enc ++ tail) = some (values,tail) := by
  induction values with
  | nil => rfl
  | cons a values ih =>
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,many_succ,hr]
    simp only [ih]

lemma field_count_bound {α : Type} (enc : α → List Bool) (hp : ∀ a, 0 < (enc a).length)
    (values : List α) : values.length ≤ (values.flatMap enc).length := by
  induction values with
  | nil => simp
  | cons a values ih =>
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    have hh := hp a
    omega

lemma readMany_suffix {α : Type} (enc : α → List Bool)
    (reader : List Bool → Option (α × List Bool))
    (hr : ∀ a tail, reader (enc a ++ tail) = some (a,tail))
    (hp : ∀ a, 0 < (enc a).length) (values : List α) (tail : List Bool) :
    readMany reader values.length (values.flatMap enc ++ tail) = some (values,tail) := by
  have hc : values.length ≤ (values.flatMap enc ++ tail).length := by
    have hh := field_count_bound enc hp values
    simp only [List.length_append]
    omega
  change (if values.length ≤ (values.flatMap enc ++ tail).length then
    many reader values.length (values.flatMap enc ++ tail) else none) = _
  rw [if_pos hc]
  exact many_suffix enc reader hr values tail

lemma packet_roundtrip (header : List ℕ) (integers : List ℤ) (rationals : List ℚ) :
    readPacket (Conway.Shared.convexBinaryCodec header integers rationals) =
      some (header,integers,rationals) := by
  change readPacket (encNat header.length ++ header.flatMap encNat ++
    encNat integers.length ++ integers.flatMap encInt ++
    encNat rationals.length ++ rationals.flatMap encRat) = _
  have hlast : readMany readRational rationals.length (rationals.flatMap encRat) = some (rationals,[]) := by
    simpa using readMany_suffix encRat readRational rational_suffix encRat_positive rationals []
  simp [readPacket,List.append_assoc,natural_suffix,hlast,
    readMany_suffix encNat readNatural natural_suffix encNat_positive,
    readMany_suffix encInt readInteger integer_suffix encInt_positive]

#print axioms fold_bits
#print axioms natural_suffix
#print axioms integer_suffix
#print axioms rational_suffix
#print axioms readMany_suffix
#print axioms packet_roundtrip

lemma ofFn_getD (q : ℕ) (z : Fin q → ℚ) (j : Fin q) :
    (List.ofFn z).getD j.val 0 = z j := by
  simp [List.getD_eq_getElem?_getD,j.isLt]

def flatRows (m q : ℕ) (matrix : Fin m → Fin q → ℚ) : List ℚ :=
  (List.ofFn (fun i => List.ofFn (matrix i))).flatten

lemma flatRows_length (m q : ℕ) (matrix : Fin m → Fin q → ℚ) :
    (flatRows m q matrix).length = m*q := by
  simp [flatRows,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const,nsmul_eq_mul]

lemma flatRows_get (m q : ℕ) (matrix : Fin m → Fin q → ℚ) (i : Fin m) (j : Fin q) :
    (flatRows m q matrix).getD (i.val*q+j.val) 0 = matrix i j := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have hshape : flatRows (m+1) q matrix = List.ofFn (matrix 0) ++
        flatRows m q (fun r => matrix r.succ) := by
      simp [flatRows,List.ofFn_succ]
    refine Fin.cases ?_ (fun r => ?_) i
    · simp only [Fin.val_zero,zero_mul,zero_add]
      rw [hshape,List.getD_append (List.ofFn (matrix 0)) _ 0 j.val (by simpa using j.isLt)]
      exact ofFn_getD q (matrix 0) j
    · change (flatRows (m+1) q matrix).getD ((r.val+1)*q+j.val) 0 = matrix r.succ j
      have hindex : (List.ofFn (matrix 0)).length ≤ (r.val+1)*q+j.val := by
        simp only [List.length_ofFn,Nat.add_mul,Nat.one_mul]
        omega
      rw [hshape,List.getD_append_right (List.ofFn (matrix 0)) _ 0 _ hindex]
      have heq : (r.val+1)*q+j.val-(List.ofFn (matrix 0)).length = r.val*q+j.val := by
        simp only [List.length_ofFn,Nat.add_mul,Nat.one_mul]
        omega
      rw [heq]
      exact ih (fun r => matrix r.succ) r

lemma legacy_rows (m q : ℕ) (matrix : Fin m → Fin q → ℚ) :
    (List.finRange m).flatMap (fun i => (List.finRange q).map (matrix i)) = flatRows m q matrix := by
  simp [flatRows,List.flatMap_def,List.finRange,List.map_ofFn,Function.comp_def]

lemma inverse_roundtrip (m : ℕ) (flag : Bool) (matrix : Matrix (Fin m) (Fin m) ℚ) :
    inverseReply m (Conway.Shared.convexBinaryCodec [if flag then 1 else 0,m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (matrix i)))) = some (flag,matrix) := by
  have hlen : ((List.finRange m).flatMap (fun i => (List.finRange m).map (matrix i))).length = m*m := by
    simpa only [flatRows_length] using congrArg List.length (legacy_rows m m (fun i j => matrix i j))
  have hm : (fun i j : Fin m =>
      ((List.finRange m).flatMap (fun r => (List.finRange m).map (matrix r))).getD (i.val*m+j.val) 0) = matrix := by
    funext i j
    exact (congrArg (fun xs : List ℚ => xs.getD (i.val*m+j.val) 0)
      (legacy_rows m m (fun r k => matrix r k))).trans (flatRows_get m m (fun r k => matrix r k) i j)
  cases flag <;> simp [inverseReply,packet_roundtrip,hlen]
  all_goals
    apply Prod.ext
    · rfl
    · ext i j
      simpa only [List.getD_eq_getElem?_getD] using congrFun (congrFun hm i) j

lemma objective_roundtrip (q : ℕ) (z : Fin q → ℚ) :
    objectiveReply q (Conway.Shared.convexBinaryCodec [q] [] (List.ofFn z)) = some z := by
  simp only [objectiveReply,packet_roundtrip,Option.bind_some]
  dsimp only [Bind.bind,Option.bind]
  rw [if_pos (by simp)]
  apply congrArg some
  funext j
  exact ofFn_getD q z j

lemma evaluation_roundtrip (n q : ℕ) (value : ℚ) (gradient : Fin q → ℚ) (probability : Fin n → ℚ) :
    evaluationReply n q (Conway.Shared.convexBinaryCodec [q+1,n] []
      (value :: (List.ofFn gradient ++ List.ofFn probability))) = some (value,gradient,probability) := by
  have hg (j : Fin q) :
      (value :: (List.ofFn gradient ++ List.ofFn probability)).getD (j.val+1) 0 = gradient j := by
    change (List.ofFn gradient ++ List.ofFn probability).getD j.val 0 = gradient j
    rw [List.getD_append (List.ofFn gradient) _ 0 j.val (by simpa using j.isLt)]
    exact ofFn_getD q gradient j
  have hp (i : Fin n) :
      (value :: (List.ofFn gradient ++ List.ofFn probability)).getD (q+1+i.val) 0 = probability i := by
    have hidx : q+1+i.val = (q+i.val)+1 := by omega
    rw [hidx]
    change (List.ofFn gradient ++ List.ofFn probability).getD (q+i.val) 0 = probability i
    rw [List.getD_append_right (List.ofFn gradient) _ 0 (q+i.val) (by simp)]
    simpa using ofFn_getD n probability i
  have hlen : (value :: (List.ofFn gradient ++ List.ofFn probability)).length = 1+q+n := by
    simp; omega
  simp only [evaluationReply,packet_roundtrip,Option.bind_some]
  dsimp only [Bind.bind,Option.bind]
  rw [if_pos (by simp [hlen])]
  apply congrArg some
  exact Prod.ext rfl (Prod.ext (funext hg) (funext hp))

lemma registered_decoders : Conway.Shared.convexBackendReplyDecoders =
    (readPacket,inverseReply,objectiveReply,evaluationReply) := by
  rfl

#print axioms inverse_roundtrip
#print axioms objective_roundtrip
#print axioms evaluation_roundtrip
#print axioms registered_decoders

end LemmaReplyDecoderData

theorem Conway.Proofs.convexBackendReplyRoundTrips : Conway.Targets.convexBackendReplyRoundTrips := by
  unfold Conway.Targets.convexBackendReplyRoundTrips
  rw [LemmaReplyDecoderData.registered_decoders]
  exact ⟨LemmaReplyDecoderData.packet_roundtrip,LemmaReplyDecoderData.inverse_roundtrip,
    LemmaReplyDecoderData.objective_roundtrip,LemmaReplyDecoderData.evaluation_roundtrip⟩

#print axioms Conway.Proofs.convexBackendReplyRoundTrips
