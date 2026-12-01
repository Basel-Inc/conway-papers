import ConwayLane.Nla.Lemmas

open scoped BigOperators
set_option maxHeartbeats 2000000

namespace LemmaComputedChart

lemma inverse_scan_projection (N d : ℕ) (v : Fin N → Fin d → ℚ)
    (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) :
    (Conway.Shared.convexGreedyInverseBasisData N d v source response).1 =
    (Conway.Shared.convexGreedyRationalBasisData N d v source
      (fun m A => (response m A).1)).1 := by
  induction source using List.reverseRecOn with
  | nil => rfl
  | append_singleton source b ih =>
    let update : List (Fin N) → List (Fin N) := fun rows =>
      let candidate := rows++[b]
      let gram : Matrix (Fin candidate.length) (Fin candidate.length) ℚ :=
        fun i j => ∑ k, v (candidate.get i) k*v (candidate.get j) k
      if (response candidate.length gram).1 then candidate else rows
    have hi : (Conway.Shared.convexGreedyInverseBasisData N d v (source++[b]) response).1 =
        update (Conway.Shared.convexGreedyInverseBasisData N d v source response).1 := by
      dsimp only [Conway.Shared.convexGreedyInverseBasisData,update]
      rw [List.foldl_append]
      rfl
    have hp : (Conway.Shared.convexGreedyRationalBasisData N d v (source++[b])
        (fun m A => (response m A).1)).1 = update
        (Conway.Shared.convexGreedyRationalBasisData N d v source
          (fun m A => (response m A).1)).1 := by
      dsimp only [Conway.Shared.convexGreedyRationalBasisData,update]
      rw [List.foldl_append]
      rfl
    exact hi.trans ((congrArg update ih).trans hp.symm)

lemma inverse_scan_basis
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0) :
    let rows := (Conway.Shared.convexGreedyInverseBasisData N d v source response).1
    rows.Sublist source ∧ rows.length ≤ d ∧
    LinearIndependent ℝ (fun i : Fin rows.length =>
      WithLp.toLp 2 (fun k => (v (rows.get i) k : ℝ))) ∧
    Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) ''
      {i : Fin N | i ∈ rows}) =
    Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) ''
      {i : Fin N | i ∈ source}) := by
  dsimp only
  rw [inverse_scan_projection]
  have hh := basis N d v source (fun m A => (response m A).1) hflag
  dsimp only at hh
  exact ⟨hh.1,hh.2.2.2.1,hh.2.1,hh.2.2.1⟩

def gramTransaction (N d : ℕ) (v : Fin N → Fin d → ℚ)
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) (candidate : List (Fin N)) :
    List Bool × List Bool × ℕ :=
  let m := candidate.length
  let gram : Matrix (Fin m) (Fin m) ℚ :=
    fun i j => ∑ k, v (candidate.get i) k*v (candidate.get j) k
  let answer := response m gram
  (Conway.Shared.convexBinaryCodec [m] []
    ((List.finRange m).flatMap (fun i => (List.finRange m).map (gram i))),
   Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
    ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i))),answer.2.2)

lemma inverse_scan_transactions (N d : ℕ) (v : Fin N → Fin d → ℚ)
    (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) :
    (Conway.Shared.convexGreedyInverseBasisData N d v source response).2 =
    ((Conway.Shared.convexGreedyRationalBasisData N d v source
      (fun m A => (response m A).1)).2).map (gramTransaction N d v response) := by
  induction source using List.reverseRecOn with
  | nil => rfl
  | append_singleton source b ih =>
    have hi : (Conway.Shared.convexGreedyInverseBasisData N d v (source++[b]) response).2 =
        (Conway.Shared.convexGreedyInverseBasisData N d v source response).2 ++
        [gramTransaction N d v response
          ((Conway.Shared.convexGreedyInverseBasisData N d v source response).1++[b])] := by
      dsimp only [Conway.Shared.convexGreedyInverseBasisData,gramTransaction]
      rw [List.foldl_append]
      rfl
    have hp : (Conway.Shared.convexGreedyRationalBasisData N d v (source++[b])
        (fun m A => (response m A).1)).2 =
        (Conway.Shared.convexGreedyRationalBasisData N d v source
          (fun m A => (response m A).1)).2 ++
        [(Conway.Shared.convexGreedyRationalBasisData N d v source
          (fun m A => (response m A).1)).1++[b]] := by
      dsimp only [Conway.Shared.convexGreedyRationalBasisData]
      rw [List.foldl_append]
      rfl
    rw [hi,hp,List.map_append,List.map_singleton,ih,inverse_scan_projection]

lemma inverse_scan_candidate_bounds
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0) :
    ∀ transaction ∈ (Conway.Shared.convexGreedyInverseBasisData N d v source response).2,
      ∃ candidate : List (Fin N), candidate.Sublist source ∧ candidate.length ≤ d+1 ∧
        transaction = gramTransaction N d v response candidate := by
  intro transaction ht
  rw [inverse_scan_transactions] at ht
  obtain ⟨candidate,hc,rfl⟩ := List.mem_map.mp ht
  have hh := basis N d v source (fun m A => (response m A).1) hflag
  have hb := hh.2.2.2.2.2 candidate hc
  exact ⟨candidate,hb.1,hb.2,rfl⟩

#print axioms inverse_scan_projection
#print axioms inverse_scan_basis
#print axioms inverse_scan_transactions
#print axioms inverse_scan_candidate_bounds

lemma inverse_scan_count
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0) :
    (Conway.Shared.convexGreedyInverseBasisData N d v source response).2.length = source.length := by
  rw [inverse_scan_transactions,List.length_map]
  exact (basis N d v source (fun m A => (response m A).1) hflag).2.2.2.2.1

lemma inverse_scan_inputs
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (N d S D : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0)
    (hS : 2 ≤ S) (hd : d ≤ S+1) (hD : 0 < D) (hDb : D ≤ 2^(6*S^2))
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(6*S^2))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(D : ℚ)) :
    ∀ transaction ∈ (Conway.Shared.convexGreedyInverseBasisData N d v source response).2,
      transaction.1.length ≤ 10^6*(S+3)^4 := by
  intro transaction ht
  obtain ⟨candidate,hsub,hlen,rfl⟩ :=
    inverse_scan_candidate_bounds basis N d v source response hflag transaction ht
  have hh := auxiliary.1.1 S candidate.length d D
    (fun i k => a (candidate.get i) k) (fun i k => v (candidate.get i) k)
    hS (by omega) hd hD hDb (fun i k => ha (candidate.get i) k)
    (fun i k => hv (candidate.get i) k)
  exact hh.2

#print axioms inverse_scan_count
#print axioms inverse_scan_inputs

lemma inverse_scan_calls
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (R C k : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0)
    (hrun : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      Conway.Shared.convexBitRuns R program
        (Conway.Shared.convexBinaryCodec [m] []
          ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i))))
        (Conway.Shared.convexBinaryCodec [if (response m A).1 then 1 else 0,m] []
          ((List.finRange m).flatMap (fun i => (List.finRange m).map ((response m A).2.1 i))))
        (response m A).2.2)
    (htime : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      let input := Conway.Shared.convexBinaryCodec [m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
      (response m A).2.2 ≤ C*(input.length+1)^k)
    (N d S D : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (source : List (Fin N))
    (hS : 2 ≤ S) (hd : d ≤ S+1) (hD : 0 < D) (hDb : D ≤ 2^(6*S^2))
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(6*S^2))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(D : ℚ)) :
    let L : ℕ := 10^6*(S+3)^4
    ∀ transaction ∈ (Conway.Shared.convexGreedyInverseBasisData N d v source response).2,
      Conway.Shared.convexBitRuns R program transaction.1 transaction.2.1 transaction.2.2 ∧
      transaction.1.length ≤ L ∧ transaction.2.2 ≤ C*(L+1)^k ∧
      transaction.2.1.length ≤ L+C*(L+1)^k := by
  dsimp only
  intro transaction ht
  have hinput := inverse_scan_inputs basis auxiliary N d S D a v source response
    hflag hS hd hD hDb ha hv transaction ht
  obtain ⟨candidate,hsub,hlen,htrans⟩ :=
    inverse_scan_candidate_bounds basis N d v source response hflag transaction ht
  let gram : Matrix (Fin candidate.length) (Fin candidate.length) ℚ :=
    fun i j => ∑ l, v (candidate.get i) l*v (candidate.get j) l
  have hactual : Conway.Shared.convexBitRuns R program transaction.1 transaction.2.1
      transaction.2.2 := by
    simpa only [htrans,gramTransaction,gram] using hrun candidate.length gram
  have hraw : transaction.2.2 ≤ C*(transaction.1.length+1)^k := by
    simpa only [htrans,gramTransaction,gram] using htime candidate.length gram
  have hcap : transaction.2.2 ≤ C*(10^6*(S+3)^4+1)^k := hraw.trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hinput 1) k))
  exact ⟨hactual,hinput,hcap,(analytic.1 R program _ _ _ hactual).trans
    (Nat.add_le_add hinput hcap)⟩

lemma inverse_scan_time_sum
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0)
    (cap : ℕ)
    (htime : ∀ transaction ∈ (Conway.Shared.convexGreedyInverseBasisData N d v source response).2,
      transaction.2.2 ≤ cap) :
    (((Conway.Shared.convexGreedyInverseBasisData N d v source response).2).map
      (fun transaction => transaction.2.2)).sum ≤ source.length*cap := by
  have hh := List.sum_le_length_nsmul
    (((Conway.Shared.convexGreedyInverseBasisData N d v source response).2).map
      (fun transaction => transaction.2.2)) cap (by
      intro t ht
      obtain ⟨transaction,hm,rfl⟩ := List.mem_map.mp ht
      exact htime transaction hm)
  simpa [List.length_map,inverse_scan_count basis N d v source response hflag,
    nsmul_eq_mul] using hh

#print axioms inverse_scan_calls
#print axioms inverse_scan_time_sum

lemma computed_chart_count
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ Matrix.det A ≠ 0) :
    (Conway.Shared.convexComputedNormalChartData N d v J response).2.2.2.2.2.2.length ≤ N+d+2 := by
  classical
  dsimp only [Conway.Shared.convexComputedNormalChartData]
  simp only [List.length_append,List.length_cons,List.length_nil]
  rw [inverse_scan_count basis N d v _ response hflag,
    inverse_scan_count basis d _ _ _ response hflag]
  have hh : ((List.finRange N).filter (fun i => decide (i ∈ J))).length ≤ N := by
    simpa using List.length_filter_le (fun i => decide (i ∈ J)) (List.finRange N)
  simp only [List.length_finRange]
  omega

#print axioms computed_chart_count

lemma column_span_dimension (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℚ)
    (hrows : LinearIndependent ℝ (fun i k => (A i k : ℝ))) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range
      (fun j => WithLp.toLp 2 (fun i => (A i j : ℝ))))) = r := by
  let AR : Matrix (Fin r) (Fin d) ℝ := fun i j => (A i j : ℝ)
  let e := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  have hm : (Submodule.span ℝ (Set.range AR.col)).map e.toLinearMap =
      Submodule.span ℝ (Set.range (fun j => WithLp.toLp 2 (fun i => (A i j : ℝ)))) := by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨z,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨AR.col j,⟨j,rfl⟩,rfl⟩
  have he := e.finrank_map_eq (Submodule.span ℝ (Set.range AR.col))
  rw [hm] at he
  rw [he,← AR.rank_eq_finrank_span_cols]
  simpa only [Fintype.card_fin] using hrows.rank_matrix

lemma computed_pivot_length
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℚ)
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m M, (response m M).1 = true ↔ Matrix.det M ≠ 0)
    (hrows : LinearIndependent ℝ (fun i k => (A i k : ℝ))) :
    (Conway.Shared.convexGreedyInverseBasisData d r (fun j i => A i j)
      (List.finRange d) response).1.length = r := by
  let pivots := (Conway.Shared.convexGreedyInverseBasisData d r (fun j i => A i j)
    (List.finRange d) response).1
  let w : Fin d → EuclideanSpace ℝ (Fin r) :=
    fun j => WithLp.toLp 2 (fun i => (A i j : ℝ))
  have hh := inverse_scan_basis basis d r (fun j i => A i j) (List.finRange d) response hflag
  change pivots.Sublist (List.finRange d) ∧ pivots.length ≤ r ∧
    LinearIndependent ℝ (fun i : Fin pivots.length => w (pivots.get i)) ∧
    Submodule.span ℝ (w '' {i | i ∈ pivots}) =
      Submodule.span ℝ (w '' {i | i ∈ List.finRange d}) at hh
  have hrange : Set.range (fun i : Fin pivots.length => w (pivots.get i)) =
      w '' {i | i ∈ pivots} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨pivots.get i,List.get_mem pivots i,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
      exact ⟨j,congrArg w hj⟩
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin pivots.length => w (pivots.get i))) =
      Submodule.span ℝ (Set.range w) := by
    rw [hrange,hh.2.2.2]
    simp
  have hdim := finrank_span_eq_card hh.2.2.1
  rw [hspan] at hdim
  have hd := column_span_dimension r d A hrows
  change Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = r at hd
  simpa only [Fintype.card_fin,hd] using hdim.symm

#print axioms column_span_dimension
#print axioms computed_pivot_length

end LemmaComputedChart

namespace LemmaComputedChart

lemma computed_pivot_nonsingular
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℚ)
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m M, (response m M).1 = true ↔ Matrix.det M ≠ 0)
    (hrows : LinearIndependent ℝ (fun i k => (A i k : ℝ))) :
    let pivots := (Conway.Shared.convexGreedyInverseBasisData d r (fun j i => A i j)
      (List.finRange d) response).1
    Matrix.det (fun i j : Fin r => match pivots[j.val]? with
      | some l => A i l
      | none => 0) ≠ 0 := by
  let pivots := (Conway.Shared.convexGreedyInverseBasisData d r (fun j i => A i j)
    (List.finRange d) response).1
  have hlen : pivots.length = r := computed_pivot_length basis r d A response hflag hrows
  let pivot : Fin r → Fin d := fun j => pivots.get (finCongr hlen.symm j)
  have hlookup (j : Fin r) : pivots[j.val]? = some (pivot j) := by
    have hj : j.val < pivots.length := by omega
    simp only [List.getElem?_eq_getElem hj,pivot,List.get_eq_getElem,finCongr_apply_coe]
  have hh := inverse_scan_basis basis d r (fun j i => A i j) (List.finRange d) response hflag
  have hli := hh.2.2.1
  have hraw : LinearIndependent ℝ (fun j : Fin pivots.length => fun i => (A i (pivots.get j) : ℝ)) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap
    exact hli
  have hcomp : LinearIndependent ℝ (fun j : Fin r => fun i => (A i (pivot j) : ℝ)) := by
    exact hraw.comp (finCongr hlen.symm) (finCongr hlen.symm).injective
  let CR : Matrix (Fin r) (Fin r) ℝ := fun i j => (A i (pivot j) : ℝ)
  have hunit : IsUnit CR := Matrix.linearIndependent_col_iff_isUnit.mp hcomp
  have hdet : CR.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det CR).mp hunit)
  let CQ : Matrix (Fin r) (Fin r) ℚ := fun i j => A i (pivot j)
  have hCQ : CQ.det ≠ 0 := by
    intro hz
    have hc : (CQ.det : ℝ) = CR.det := (Rat.castHom ℝ).map_det CQ
    apply hdet
    rw [← hc,hz]
    norm_num
  change Matrix.det (fun i j : Fin r => match pivots[j.val]? with
    | some l => A i l
    | none => 0) ≠ 0
  simpa only [hlookup] using hCQ

lemma list_complement (d : ℕ) (pivots : List (Fin d)) (hp : pivots.Nodup) :
    let free := (List.finRange d).filter (fun i => decide (i ∉ pivots))
    pivots.length+free.length = d ∧ Function.Injective pivots.get ∧
      Function.Injective free.get ∧
      Disjoint (Set.range pivots.get) (Set.range free.get) ∧
      Set.range pivots.get ∪ Set.range free.get = Set.univ := by
  classical
  let free := (List.finRange d).filter (fun i => decide (i ∉ pivots))
  have hf : free.Nodup := (List.nodup_finRange d).filter _
  have hset : free.toFinset = pivots.toFinsetᶜ := by
    ext i
    simp [free]
  have hlength : free.length = d-pivots.length := by
    rw [← List.toFinset_card_of_nodup hf,hset,Finset.card_compl]
    simp [List.toFinset_card_of_nodup hp]
  have hple : pivots.length ≤ d := by
    simpa using Fintype.card_le_of_injective pivots.get hp.injective_get
  refine ⟨?_,hp.injective_get,hf.injective_get,?_,?_⟩
  · change pivots.length+free.length = d
    rw [hlength]
    omega
  · apply Set.disjoint_left.mpr
    rintro i ⟨j,rfl⟩ ⟨k,hk⟩
    have hm : free.get k ∈ free := List.get_mem _ _
    have hn : free.get k ∉ pivots := by simpa only [free,List.mem_filter,
      List.mem_finRange,decide_eq_true_eq,true_and] using hm
    exact hn (hk ▸ List.get_mem pivots j)
  · ext i
    constructor
    · intro _; trivial
    · intro _
      by_cases hi : i ∈ pivots
      · left
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
        exact ⟨j,hj⟩
      · right
        have hm : i ∈ free := by simp [free,hi]
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hm
        exact ⟨j,hj⟩

#print axioms computed_pivot_nonsingular
#print axioms list_complement

lemma recorded_graph_rows (r d : ℕ) (pivots : List (Fin d))
    (hlen : pivots.length = r) (hp : pivots.Nodup)
    (block : Matrix (Fin r)
      (Fin ((List.finRange d).filter (fun i => decide (i ∉ pivots))).length) ℚ) :
    let free := (List.finRange d).filter (fun i => decide (i ∉ pivots))
    let pivot : Fin r → Fin d := fun j => pivots.get (finCongr hlen.symm j)
    let K : Matrix (Fin d) (Fin free.length) ℚ := fun i j =>
      (if free.get j = i then 1 else 0) -
        ∑ l : Fin r, if pivots[l.val]? = some i then block l j else 0
    (∀ i k, K (pivot i) k = -block i k) ∧
      (∀ i k, K (free.get i) k = if i = k then 1 else 0) := by
  classical
  let free := (List.finRange d).filter (fun i => decide (i ∉ pivots))
  let pivot : Fin r → Fin d := fun j => pivots.get (finCongr hlen.symm j)
  have hlookup (j : Fin r) : pivots[j.val]? = some (pivot j) := by
    have hj : j.val < pivots.length := by omega
    simp only [List.getElem?_eq_getElem hj,pivot,List.get_eq_getElem,finCongr_apply_coe]
  have hpinj : Function.Injective pivot := hp.injective_get.comp (finCongr hlen.symm).injective
  have hfinj : Function.Injective free.get := ((List.nodup_finRange d).filter _).injective_get
  have hn (i : Fin free.length) : free.get i ∉ pivots := by
    have hm := List.get_mem free i
    simpa only [free,List.mem_filter,List.mem_finRange,decide_eq_true_eq,true_and] using hm
  have hpf (i : Fin r) (k : Fin free.length) : free.get k ≠ pivot i := by
    intro heq
    exact hn k (heq ▸ List.get_mem pivots (finCongr hlen.symm i))
  dsimp only
  constructor
  · intro i k
    change (if free.get k = pivot i then (1 : ℚ) else 0) -
      (∑ l : Fin r, if pivots[l.val]? = some (pivot i) then block l k else 0) = -block i k
    simp only [if_neg (hpf i k),hlookup,Option.some.injEq,hpinj.eq_iff]
    simp
  · intro i k
    change (if free.get k = free.get i then (1 : ℚ) else 0) -
      (∑ l : Fin r, if pivots[l.val]? = some (free.get i) then block l k else 0) = _
    have hnot (l : Fin r) : pivots[l.val]? ≠ some (free.get i) := by
      rw [hlookup]
      intro heq
      exact hn i ((Option.some.inj heq) ▸ List.get_mem pivots (finCongr hlen.symm l))
    simp only [if_neg (hnot _),Finset.sum_const_zero,sub_zero,hfinj.eq_iff]
    simp only [eq_comm]

#print axioms recorded_graph_rows

lemma computed_chart_geometry
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m M, (response m M).1 = true ↔ Matrix.det M ≠ 0)
    (hinv : ∀ m M, (response m M).2.1 = M⁻¹) :
    let result := Conway.Shared.convexComputedNormalChartData N d v J response
    Conway.Shared.convexCanonicalNormalChart N d result.1 v J result.2.1 result.2.2.1 := by
  classical
  let source := (List.finRange N).filter (fun i => decide (i ∈ J))
  let rows := (Conway.Shared.convexGreedyInverseBasisData N d v source response).1
  let r := rows.length
  let A : Matrix (Fin r) (Fin d) ℚ := fun i j => v (rows.get i) j
  let columns : Fin d → Fin r → ℚ := fun j i => A i j
  let pivots := (Conway.Shared.convexGreedyInverseBasisData d r columns (List.finRange d) response).1
  have hb := inverse_scan_basis basis N d v source response hflag
  change rows.Sublist source ∧ rows.length ≤ d ∧
    LinearIndependent ℝ (fun i : Fin rows.length => WithLp.toLp 2 (fun k => (v (rows.get i) k : ℝ))) ∧
    Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) '' {i | i ∈ rows}) =
      Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) '' {i | i ∈ source}) at hb
  have hraw : LinearIndependent ℝ (fun i : Fin r => fun k => (A i k : ℝ)) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    exact hb.2.2.1
  have hlen : pivots.length = r := computed_pivot_length basis r d A response hflag hraw
  have hcb := inverse_scan_basis basis d r columns (List.finRange d) response hflag
  have hp : pivots.Nodup := (List.nodup_finRange d).sublist hcb.1
  let free := (List.finRange d).filter (fun i => decide (i ∉ pivots))
  let pivot : Fin r → Fin d := fun j => pivots.get (finCongr hlen.symm j)
  let C : Matrix (Fin r) (Fin r) ℚ := fun i j =>
    match pivots[j.val]? with | some l => A i l | none => 0
  let F : Matrix (Fin r) (Fin free.length) ℚ := fun i j => A i (free.get j)
  let gram : Matrix (Fin r) (Fin r) ℚ := fun i j => ∑ l, A i l*A j l
  let block := (response r C).2.1*F
  let K : Matrix (Fin d) (Fin free.length) ℚ := fun i j =>
    (if free.get j = i then 1 else 0)-
      ∑ l : Fin r, if pivots[l.val]? = some i then block l j else 0
  let P : Matrix (Fin d) (Fin d) ℚ := 1-A.transpose*(response r gram).2.1*A
  have hlookup (j : Fin r) : pivots[j.val]? = some (pivot j) := by
    have hj : j.val < pivots.length := by omega
    simp only [List.getElem?_eq_getElem hj,pivot,List.get_eq_getElem,finCongr_apply_coe]
  have hCeq : C = fun i j => v (rows.get i) (pivot j) := by
    ext i j
    simp only [C,hlookup,A]
  have hC : C.det ≠ 0 := computed_pivot_nonsingular basis r d A response hflag hraw
  have hpartition := list_complement d pivots hp
  have hpinj : Function.Injective pivot := hp.injective_get.comp (finCongr hlen.symm).injective
  have hrangep : Set.range pivot = Set.range pivots.get := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨finCongr hlen.symm i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨finCongr hlen i,by simp [pivot]⟩
  have hrowsNodup : rows.Nodup := ((List.nodup_finRange N).filter _).sublist hb.1
  have hrowsJ (i : Fin r) : rows.get i ∈ J := by
    have hm := hb.1.subset (List.get_mem rows i)
    simpa [source] using hm
  have hspan : Submodule.span ℝ (Set.range
      (fun i : Fin r => WithLp.toLp 2 (fun k => (v (rows.get i) k : ℝ)))) =
      Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) '' (J : Set (Fin N))) := by
    have heq : Set.range (fun i : Fin r => WithLp.toLp 2 (fun k => (v (rows.get i) k : ℝ))) =
        (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) '' {i | i ∈ rows} := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨rows.get i,List.get_mem rows i,rfl⟩
      · rintro ⟨i,hi,rfl⟩
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
        exact ⟨j,congrArg (fun n => WithLp.toLp 2 (fun k => (v n k : ℝ))) hj⟩
    rw [heq,hb.2.2.2]
    congr 2
    ext i
    simp [source]
  have hg := recorded_graph_rows r d pivots hlen hp block
  have hgram : gram = A*A.transpose := by
    ext i j
    simp only [gram,Matrix.mul_apply,Matrix.transpose_apply]
  change Conway.Shared.convexCanonicalNormalChart N d free.length v J K P
  refine ⟨r,rows.get,pivot,free.get,?_,hrowsNodup.injective_get,hrowsJ,hspan,
    hpinj,hpartition.2.2.1,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hlen] using hpartition.1
  · rw [hrangep]; exact hpartition.2.2.2.1
  · rw [hrangep]; exact hpartition.2.2.2.2
  · simpa only [hCeq] using hC
  · intro i k
    calc
      K (pivot i) k = -block i k := hg.1 i k
      _ = _ := by dsimp only [block]; rw [hinv r C,hCeq]
  · exact hg.2
  · dsimp only [P]
    rw [hinv r gram,hgram]

#print axioms computed_chart_geometry

def inverseTransaction
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) : List Bool × List Bool × ℕ :=
  let answer := response m A
  (Conway.Shared.convexBinaryCodec [m] []
    ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i))),
   Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
    ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i))),answer.2.2)

def CallBound (R C k L : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (transaction : List Bool × List Bool × ℕ) : Prop :=
  Conway.Shared.convexBitRuns R program transaction.1 transaction.2.1 transaction.2.2 ∧
    transaction.1.length ≤ L ∧ transaction.2.2 ≤ C*(L+1)^k ∧
    transaction.2.1.length ≤ L+C*(L+1)^k

lemma one_inverse_call (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (R C k L : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hrun : let tr := inverseTransaction response m A
      Conway.Shared.convexBitRuns R program tr.1 tr.2.1 tr.2.2)
    (htime : (response m A).2.2 ≤ C*((inverseTransaction response m A).1.length+1)^k)
    (hinput : (inverseTransaction response m A).1.length ≤ L) :
    CallBound R C k L program (inverseTransaction response m A) := by
  have ht : (response m A).2.2 ≤ C*(L+1)^k := htime.trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hinput 1) k))
  exact ⟨hrun,hinput,ht,(analytic.1 R program _ _ _ hrun).trans (Nat.add_le_add hinput ht)⟩

lemma reduced (D : ℕ) (n : ℤ) (r : ℚ)
    (hD : 0 < D) (hr : r = (n : ℚ) / (D : ℚ)) :
    r.num.natAbs ≤ n.natAbs ∧ r.den ≤ D := by
  have hrepr : r = Rat.divInt n (D : ℤ) := by
    simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hr
  rcases Rat.num_den_mk (q := r) (n := n) (d := (D : ℤ))
      (by exact_mod_cast (ne_of_gt hD)) hrepr with ⟨c,hn,hcD⟩
  have hrd : (0 : ℤ) < r.den := by exact_mod_cast r.den_pos
  have hcprod : (0 : ℤ) < c * (r.den : ℤ) := by rw [← hcD]; exact_mod_cast hD
  have hc : 0 < c := (mul_pos_iff_of_pos_right hrd).mp hcprod
  have hc1 : (1 : ℤ) ≤ c := by omega
  constructor
  · rw [hn,Int.natAbs_mul]
    have hcabs : 1 ≤ c.natAbs := by omega
    calc
      _ = 1 * r.num.natAbs := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcabs
  · have hh : (r.den : ℤ) ≤ (D : ℤ) := by
      calc
        _ = 1 * (r.den : ℤ) := by ring
        _ ≤ c * (r.den : ℤ) := mul_le_mul_of_nonneg_right hc1 hrd.le
        _ = D := hcD.symm
    exact_mod_cast hh

#print axioms one_inverse_call

def InverseSpec (R C k : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ) : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
    let tr := inverseTransaction response m A
    ((response m A).1 = true ↔ A.det ≠ 0) ∧ (response m A).2.1 = A⁻¹ ∧
      Conway.Shared.convexBitRuns R program tr.1 tr.2.1 tr.2.2 ∧
      tr.2.2 ≤ C*(tr.1.length+1)^k

lemma computed_chart_call_bounds
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (R Ctime k : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hspec : InverseSpec R Ctime k program response)
    (N d S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) :
    let result := Conway.Shared.convexComputedNormalChartData N d v J response
    let L : ℕ := 10^6*(S+3)^4
    ∀ transaction ∈ result.2.2.2.2.2.2, CallBound R Ctime k L program transaction := by
  classical
  let L : ℕ := 10^6*(S+3)^4
  let source := (List.finRange N).filter (fun i => decide (i ∈ J))
  let rowResult := Conway.Shared.convexGreedyInverseBasisData N d v source response
  let rows := rowResult.1
  let r := rows.length
  let A : Matrix (Fin r) (Fin d) ℚ := fun i j => v (rows.get i) j
  let columns : Fin d → Fin r → ℚ := fun j i => A i j
  let columnResult := Conway.Shared.convexGreedyInverseBasisData d r columns (List.finRange d) response
  let pivots := columnResult.1
  let CQ : Matrix (Fin r) (Fin r) ℚ := fun i j =>
    match pivots[j.val]? with | some l => A i l | none => 0
  let gram : Matrix (Fin r) (Fin r) ℚ := fun i j => ∑ l, A i l*A j l
  have hflag := fun m M => (hspec m M).1
  have hrun := fun m M => (hspec m M).2.2.1
  have htime := fun m M => (hspec m M).2.2.2
  have hb := inverse_scan_basis basis N d v source response hflag
  have hr : r ≤ d := hb.2.1
  have hQbig : Q ≤ 2^(6*S^2) := hQb.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have habig : ∀ i j, (a i j).natAbs ≤ 2^(6*S^2) := by
    intro i j
    exact (ha i j).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have hheight : ∀ i j, (v i j).num.natAbs ≤ 2^(20*(S+1)^2) ∧
      (v i j).den ≤ 2^(20*(S+1)^2) := by
    intro i j
    have hh := reduced Q (a i j) (v i j) hQ (hv i j)
    exact ⟨hh.1.trans ((ha i j).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))),
      hh.2.trans (hQb.trans (Nat.pow_le_pow_right (by omega) (by nlinarith)))⟩
  have hCinput : (inverseTransaction response r CQ).1.length ≤ L := by
    apply auxiliary.1.2 S r CQ hS (by omega)
    intro i j
    cases he : pivots[j.val]? with
    | none =>
      have hh : 0 < 2^(20*(S+1)^2) := by positivity
      simpa [CQ,he] using (show 1 ≤ 2^(20*(S+1)^2) by omega)
    | some l => simpa only [CQ,he] using hheight (rows.get i) l
  have hGinput : (inverseTransaction response r gram).1.length ≤ L := by
    have hh := auxiliary.1.1 S r d Q (fun i j => a (rows.get i) j) A
      hS (by omega) (by omega) hQ hQbig (fun i j => habig (rows.get i) j)
      (fun i j => hv (rows.get i) j)
    exact hh.2
  have hCcall : CallBound R Ctime k L program (inverseTransaction response r CQ) :=
    one_inverse_call analytic R Ctime k L program response r CQ (hrun r CQ) (htime r CQ) hCinput
  have hGcall : CallBound R Ctime k L program (inverseTransaction response r gram) :=
    one_inverse_call analytic R Ctime k L program response r gram (hrun r gram) (htime r gram) hGinput
  have hrowcall : ∀ transaction ∈ rowResult.2, CallBound R Ctime k L program transaction :=
    inverse_scan_calls analytic basis auxiliary R Ctime k program response hflag hrun htime
      N d S Q a v source hS (by omega) hQ hQbig habig hv
  have hcolcall : ∀ transaction ∈ columnResult.2, CallBound R Ctime k L program transaction :=
    inverse_scan_calls analytic basis auxiliary R Ctime k program response hflag hrun htime
      d r S Q (fun j i => a (rows.get i) j) columns (List.finRange d)
      hS (by omega) hQ hQbig (fun j i => habig (rows.get i) j)
      (fun j i => hv (rows.get i) j)
  dsimp only
  intro transaction ht
  change transaction ∈ rowResult.2 ++ columnResult.2 ++
    [inverseTransaction response r CQ,inverseTransaction response r gram] at ht
  rcases List.mem_append.mp ht with ht | ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact hrowcall transaction ht
    · exact hcolcall transaction ht
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact hCcall
    · exact hGcall

#print axioms computed_chart_call_bounds

theorem computedNormalChartAndCalls
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds) :
    Conway.Targets.convexComputedNormalChartAndCalls := by
  intro R C k program response hspec N d S Q a v J hS hN hd hQ hQb ha hv
  change InverseSpec R C k program response at hspec
  dsimp only
  let result := Conway.Shared.convexComputedNormalChartData N d v J response
  let transactions := result.2.2.2.2.2.2
  let L : ℕ := 10^6*(S+3)^4
  have hgeometry := computed_chart_geometry basis N d v J response
    (fun m A => (hspec m A).1) (fun m A => (hspec m A).2.1)
  have hcount := computed_chart_count basis N d v J response (fun m A => (hspec m A).1)
  have hcalls := computed_chart_call_bounds analytic basis auxiliary R C k program response hspec
    N d S Q a v J hS hd hQ hQb ha hv
  refine ⟨hgeometry,hcount,hcalls,?_⟩
  have hs : (transactions.map (fun transaction => transaction.2.2)).sum ≤
      transactions.length*(C*(L+1)^k) := by
    have hh := List.sum_le_length_nsmul (transactions.map (fun transaction => transaction.2.2))
      (C*(L+1)^k) (by
        intro t ht
        obtain ⟨transaction,hmem,rfl⟩ := List.mem_map.mp ht
        exact (hcalls transaction hmem).2.2.1)
    simpa [List.length_map,nsmul_eq_mul] using hh
  calc
    _ ≤ transactions.length*(C*(L+1)^k) := hs
    _ ≤ (N+d+2)*(C*(L+1)^k) := Nat.mul_le_mul_right _ hcount
    _ = _ := by ring

#print axioms computedNormalChartAndCalls

end LemmaComputedChart

theorem Conway.Proofs.convexComputedNormalChartAndCalls
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds) :
    Conway.Targets.convexComputedNormalChartAndCalls :=
  LemmaComputedChart.computedNormalChartAndCalls analytic basis auxiliary

#print axioms Conway.Proofs.convexComputedNormalChartAndCalls
