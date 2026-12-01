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


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaCanonicalChartHeights

lemma commonScaleInverseProduct (r q : ℕ) (C : Matrix (Fin r) (Fin r) ℚ)
    (F : Matrix (Fin r) (Fin q) ℚ) (c : ℚ) (hc : c ≠ 0) (hC : C.det ≠ 0) :
    (c • C)⁻¹ * (c • F) = C⁻¹ * F := by
  have hscaled : (c • C).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hC
  have hEq : (c • C) * (C⁻¹ * F) = c • F := by
    rw [Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC),
      Matrix.one_mul]
  calc
    _ = (c • C)⁻¹ * ((c • C) * (C⁻¹ * F)) := by rw [hEq]
    _ = _ := by rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hscaled), Matrix.one_mul]

lemma canonicalKernelHeight
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    ∃ (D : ℕ) (k : Fin d → Fin q → ℤ),
      0 < D ∧ D ≤ 2 ^ (4 * S ^ 2) ∧
      (∀ i j, K i j = (k i j : ℚ) / (D : ℚ)) ∧
      (∀ i j, (k i j).natAbs ≤ 2 ^ (4 * S ^ 2)) := by
  classical
  rcases bits with ⟨⟨kernelHeight, _⟩, _⟩
  rcases chart with ⟨r, rows, pivot, free, hrq, hrowsInj, hrows, hspan,
    hp, hf, hdisj, hcover, hCv, hkp, hkf, hP⟩
  let C : Matrix (Fin r) (Fin r) ℤ := fun i j => a (rows i) (pivot j)
  let F : Matrix (Fin r) (Fin q) ℤ := fun i j => a (rows i) (free j)
  let Cq : Matrix (Fin r) (Fin r) ℚ := fun i j => (C i j : ℚ)
  let Fq : Matrix (Fin r) (Fin q) ℚ := fun i j => (F i j : ℚ)
  let Cv : Matrix (Fin r) (Fin r) ℚ := fun i j => v (rows i) (pivot j)
  let Fv : Matrix (Fin r) (Fin q) ℚ := fun i j => v (rows i) (free j)
  let c : ℚ := 1 / (Q : ℚ)
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  have hCscale : Cv = c • Cq := by
    ext i j
    change v (rows i) (pivot j) = c * (a (rows i) (pivot j) : ℚ)
    rw [hv]
    dsimp only [c]
    ring
  have hFscale : Fv = c • Fq := by
    ext i j
    change v (rows i) (free j) = c * (a (rows i) (free j) : ℚ)
    rw [hv]
    dsimp only [c]
    ring
  have hCq : Cq.det ≠ 0 := by
    intro hz
    apply hCv
    change Cv.det = 0
    rw [hCscale, Matrix.det_smul, hz, mul_zero]
  have hC : C.det ≠ 0 := by
    intro hz
    apply hCq
    have hh : (C.det : ℚ) = Cq.det := (Int.castRingHom ℚ).map_det C
    rw [← hh, hz]
    norm_num
  obtain ⟨D, part, hD, hDb, hpart, hpartb, hpartEquation⟩ := kernelHeight r q S C F
    hS (by omega) (fun i j => ha (rows i) (pivot j))
    (fun i j => ha (rows i) (free j)) hC
  have hproduct : Cv⁻¹ * Fv = Cq⁻¹ * Fq := by
    rw [hCscale, hFscale]
    exact commonScaleInverseProduct r q Cq Fq c hc hCq
  have hPivot (i : Fin r) (j : Fin q) : K (pivot i) j = (part i j : ℚ) / (D : ℚ) := by
    rw [hkp]
    change -(Cv⁻¹ * Fv) i j = _
    rw [hproduct]
    exact hpart i j
  have hcoordinate (i : Fin d) (j : Fin q) : ∃ n : ℤ,
      K i j = (n : ℚ) / (D : ℚ) ∧ n.natAbs ≤ 2 ^ (4 * S ^ 2) := by
    have hi : i ∈ Set.range pivot ∪ Set.range free := by rw [hcover]; trivial
    rcases hi with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨part l j, hPivot l j, hpartb l j⟩
    · refine ⟨if l = j then (D : ℤ) else 0, ?_, ?_⟩
      · rw [hkf]
        split_ifs <;> simp [ne_of_gt hD]
      · split_ifs
        · simpa using hDb
        · simp
  choose k hk hkb using hcoordinate
  exact ⟨D, k, hD, hDb, hk, hkb⟩

lemma canonicalFeatureHeight
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (6 * S ^ 2) ∧
      ∀ i k, ∃ n : ℤ, n.natAbs ≤ 2 ^ (6 * S ^ 2) ∧
        (∑ l, v i l * K l k) = (n : ℚ) / (E : ℚ) := by
  classical
  obtain ⟨D, kernel, hD, hDb, hkernel, hkernelb⟩ := canonicalKernelHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  rcases bits with ⟨⟨_, featureHeight, _⟩, _⟩
  obtain ⟨E, hE, hEb, hfeature⟩ := featureHeight S N d q Q D a kernel hS hd hQ hD
    hQb hDb ha hkernelb
  refine ⟨E, hE, hEb, ?_⟩
  intro i k
  obtain ⟨n, hnb, hEq⟩ := hfeature i k
  refine ⟨n, hnb, ?_⟩
  simp_rw [hv, hkernel]
  exact hEq

#print axioms commonScaleInverseProduct
#print axioms canonicalKernelHeight
#print axioms canonicalFeatureHeight

end LemmaCanonicalChartHeights

namespace LemmaStageCalls

lemma augmented_feature_height
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q n : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    let aug : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1
      (fun k => ∑ l, v (active i) l*K l k)
    ∃ (D : ℕ) (b : Fin n → Fin (q+1) → ℤ), 0 < D ∧ D ≤ 2^(6*S^2) ∧
      (∀ i k, (b i k).natAbs ≤ 2^(6*S^2)) ∧
      (∀ i k, aug i k = (b i k : ℚ)/(D : ℚ)) := by
  classical
  obtain ⟨D,hD,hDb,hrep⟩ := LemmaCanonicalChartHeights.canonicalFeatureHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  choose b hb heq using hrep
  refine ⟨D,(fun i => Fin.cases (D : ℤ) (fun k => b (active i) k)),hD,hDb,?_,?_⟩
  · intro i k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa using hDb
    · exact hb (active i) j
  · intro i k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [ne_of_gt hD]
    · exact heq (active i) j

lemma heavy_inverse_calls
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (R C k : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hspec : LemmaComputedChart.InverseSpec R C k program I)
    (N d q S Q n : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N) (H : Finset (Fin n))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    let aug : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1
      (fun k => ∑ l, v (active i) l*K l k)
    let source := (List.finRange n).filter (fun i => decide (i ∈ H))
    let txs := (Conway.Shared.convexGreedyInverseBasisData n (q+1) aug source I).2
    let L : ℕ := 10^6*(S+3)^4
    (∀ tx ∈ txs, LemmaComputedChart.CallBound R C k L program tx) ∧
      txs.length ≤ n ∧ (txs.map (fun tx => tx.2.2)).sum ≤ n*C*(L+1)^k := by
  classical
  have hq : q ≤ S := by
    rcases chart with ⟨r,rows,pivot,free,hrq,hrest⟩
    omega
  obtain ⟨D,b,hD,hDb,hb,hrep⟩ := augmented_feature_height bits N d q S Q n a v J K P
    active hS hd hQ hQb ha hv chart
  let aug : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1
    (fun k => ∑ l, v (active i) l*K l k)
  let source := (List.finRange n).filter (fun i => decide (i ∈ H))
  let txs := (Conway.Shared.convexGreedyInverseBasisData n (q+1) aug source I).2
  let L : ℕ := 10^6*(S+3)^4
  have hflag := fun m A => (hspec m A).1
  have hcalls : ∀ tx ∈ txs, LemmaComputedChart.CallBound R C k L program tx :=
    LemmaComputedChart.inverse_scan_calls analytic basis auxiliary R C k program I hflag
      (fun m A => (hspec m A).2.2.1) (fun m A => (hspec m A).2.2.2)
      n (q+1) S D b aug source hS (by omega) hD hDb hb hrep
  have hcount : txs.length ≤ n := by
    rw [LemmaComputedChart.inverse_scan_count basis n (q+1) aug source I hflag]
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange n)
  refine ⟨hcalls,hcount,?_⟩
  have hs := LemmaComputedChart.inverse_scan_time_sum basis n (q+1) aug source I hflag
    (C*(L+1)^k) (fun tx ht => (hcalls tx ht).2.2.1)
  have hsource : source.length ≤ n := by
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange n)
  exact hs.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (C*(L+1)^k) hsource)

#print axioms augmented_feature_height
#print axioms heavy_inverse_calls

abbrev Transaction := List Bool × List Bool × ℕ
abbrev Tagged := Fin 3 × Transaction
def InverseListBound (R C k L : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (xs : List Tagged) : Prop :=
  ∀ t ∈ xs, t.1 = 0 → LemmaComputedChart.CallBound R C k L program t.2

lemma inverse_tagged_list (R C k L : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (xs : List Transaction) (h : ∀ t ∈ xs, LemmaComputedChart.CallBound R C k L program t) :
    InverseListBound R C k L program (xs.map (fun t => ((0 : Fin 3),t))) := by
  intro t ht _
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
  exact h x hx

lemma inverse_tagged_append (R C k L : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (a b : List Tagged) (ha : InverseListBound R C k L program a)
    (hb : InverseListBound R C k L program b) : InverseListBound R C k L program (a++b) := by
  intro t ht hi
  rcases List.mem_append.mp ht with ht | ht
  · exact ha t ht hi
  · exact hb t ht hi

lemma inverse_tagged_primary (R C k L : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (o e : Transaction) : InverseListBound R C k L program [((1 : Fin 3),o),((2 : Fin 3),e)] := by
  intro t ht hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> norm_num at hi

lemma all_stage_inverse_calls
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (R C k : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (O : (n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
    (E : (n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) →
      (Fin q → ℚ) → ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ)
    (hspec : LemmaComputedChart.InverseSpec R C k program I)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (state : Finset (Fin N) × (Fin d → ℚ))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) :
    InverseListBound R C k (10^6*(S+3)^4) program
      (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2 := by
  classical
  let L : ℕ := 10^6*(S+3)^4
  have hchart (J : Finset (Fin N)) := LemmaComputedChart.computed_chart_call_bounds
    analytic basis auxiliary R C k program I hspec N d S Q a v J hS hd hQ hQb ha hv
  let current := Conway.Shared.convexComputedNormalChartData N d v state.1 I
  have chart := LemmaComputedChart.computed_chart_geometry basis N d v state.1 I
    (fun m A => (hspec m A).1) (fun m A => (hspec m A).2.1)
  let q := current.1
  let K := current.2.1
  let P := current.2.2.1
  let B : ℕ := 1000*(S+1)^4
  let pOBJ : ℕ := 2*(p+S+3)+8*B+4*S+32
  let pEVAL : ℕ := 2*B+S+8
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let projected : Fin N → Fin q → ℚ := fun i k => ∑ l, v i l*K l k
  let activeList := (List.finRange N).filter (fun i => decide (projected i ≠ 0))
  let n := activeList.length
  let active : Fin n → Fin N := activeList.get
  let h : Fin n → Fin q → ℚ := fun i => projected (active i)
  let weights := fun i => lambda (active i)
  let shift := fun i => ∑ l, v (active i) l*state.2 l
  let raw := (O n q pOBJ h weights shift).1
  let rounded := fun k => ((Int.floor (raw k*(2 : ℚ)^F) : ℤ) : ℚ)/(2 : ℚ)^F
  let approximate := (E n q pEVAL h weights shift rounded).2.2.1
  let tau : ℚ := 1/(64*(n : ℚ)*(2 : ℚ)^(2*B))
  let H := Finset.univ.filter (fun i : Fin n => 3*tau/2 ≤ approximate i)
  have hheavy := (heavy_inverse_calls analytic bits basis auxiliary R C k program I hspec
    N d q S Q n a v state.1 K P active H hS hd hQ hQb ha hv chart).1
  have hcurrent := inverse_tagged_list R C k L program _ (hchart state.1)
  have hrank := inverse_tagged_list R C k L program _ hheavy
  dsimp only [Conway.Shared.convexComputedRecursiveStageData]
  split_ifs with hq hf
  · exact hcurrent
  · apply inverse_tagged_append R C k L program _ _
    · exact inverse_tagged_append R C k L program _ _ hcurrent (inverse_tagged_primary R C k L program _ _)
    · exact hrank
  · apply inverse_tagged_append R C k L program _ _
    · apply inverse_tagged_append R C k L program _ _
      · exact inverse_tagged_append R C k L program _ _ hcurrent (inverse_tagged_primary R C k L program _ _)
      · exact hrank
    · exact inverse_tagged_list R C k L program _ (hchart _)

#print axioms all_stage_inverse_calls

end LemmaStageCalls


namespace LemmaComputedStageCounts
abbrev InvResponse := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
abbrev ObjResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
abbrev EvalResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
  ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ
abbrev Transaction := List Bool × List Bool × ℕ
abbrev TaggedTransaction := Fin 3 × Transaction

lemma tag_filter_length (tag wanted : Fin 3) (xs : List Transaction) :
    ((xs.map (fun t => (tag,t))).filter (fun t => decide (t.1 = wanted))).length =
      if tag = wanted then xs.length else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases ht : tag = wanted
    · have hIH : ((xs.map (fun t => (tag,t))).filter (fun t => decide (t.1 = wanted))).length = xs.length :=
        by simpa only [if_pos ht] using ih
      simpa [ht] using hIH
    · have hIH : ((xs.map (fun t => (tag,t))).filter (fun t => decide (t.1 = wanted))).length = 0 :=
        by simpa only [if_neg ht] using ih
      simpa [ht] using hIH

lemma transaction_bounds (N d : ℕ) (a b c : List Transaction) (o e : Transaction)
    (ha : a.length ≤ N+d+2) (hb : b.length ≤ N) (hc : c.length ≤ N+d+2) :
    let transactions := a.map (fun t => ((0 : Fin 3),t)) ++
      [((1 : Fin 3),o),((2 : Fin 3),e)] ++ b.map (fun t => ((0 : Fin 3),t)) ++
      c.map (fun t => ((0 : Fin 3),t))
    transactions.length ≤ 3*N+2*d+6 ∧
      (transactions.filter (fun t => decide (t.1 = 0))).length ≤ 3*N+2*d+4 ∧
      (transactions.filter (fun t => decide (t.1 = 1))).length ≤ 1 ∧
      (transactions.filter (fun t => decide (t.1 = 2))).length ≤ 1 := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
  · simp [List.filter_append,tag_filter_length]; omega
  · simp [List.filter_append,tag_filter_length]
  · simp [List.filter_append,tag_filter_length]

lemma transaction_bounds_nochild (N d : ℕ) (a b : List Transaction) (o e : Transaction)
    (ha : a.length ≤ N+d+2) (hb : b.length ≤ N) :
    let transactions := a.map (fun t => ((0 : Fin 3),t)) ++
      [((1 : Fin 3),o),((2 : Fin 3),e)] ++ b.map (fun t => ((0 : Fin 3),t))
    transactions.length ≤ 3*N+2*d+6 ∧
      (transactions.filter (fun t => decide (t.1 = 0))).length ≤ 3*N+2*d+4 ∧
      (transactions.filter (fun t => decide (t.1 = 1))).length ≤ 1 ∧
      (transactions.filter (fun t => decide (t.1 = 2))).length ≤ 1 := by
  simpa only [List.map_nil,List.append_nil] using transaction_bounds N d a b [] o e ha hb (by simp)

lemma stage_counts (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (hflag : ∀ m A, (I m A).1 = true ↔ A.det ≠ 0)
    (state : Finset (Fin N) × (Fin d → ℚ)) :
    let transactions := (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2
    transactions.length ≤ 3*N+2*d+6 ∧
      (transactions.filter (fun t => decide (t.1 = 0))).length ≤ 3*N+2*d+4 ∧
      (transactions.filter (fun t => decide (t.1 = 1))).length ≤ 1 ∧
      (transactions.filter (fun t => decide (t.1 = 2))).length ≤ 1 := by
  classical
  let current := Conway.Shared.convexComputedNormalChartData N d v state.1 I
  have hcur := LemmaComputedChart.computed_chart_count basis N d v state.1 I hflag
  change current.2.2.2.2.2.2.length ≤ N+d+2 at hcur
  dsimp only
  dsimp only [Conway.Shared.convexComputedRecursiveStageData]
  split_ifs with hq
  · simp only [List.length_map,tag_filter_length]
    change current.2.2.2.2.2.2.length ≤ 3*N+2*d+6 ∧
      (if (0 : Fin 3) = 0 then current.2.2.2.2.2.2.length else 0) ≤ 3*N+2*d+4 ∧
      (if (0 : Fin 3) = 1 then current.2.2.2.2.2.2.length else 0) ≤ 1 ∧
      (if (0 : Fin 3) = 2 then current.2.2.2.2.2.2.length else 0) ≤ 1
    norm_num
    exact ⟨by omega,by omega⟩
  · rename_i hfull
    apply transaction_bounds_nochild N d _ _ _ _ hcur
    rw [LemmaComputedChart.inverse_scan_count basis _ _ _ _ I hflag]
    apply le_trans (List.length_filter_le _ _)
    simpa only [List.length_finRange] using List.length_filter_le
      (fun i : Fin N => decide ((fun k : Fin current.1 => ∑ l, v i l*current.2.1 l k) ≠ 0)) (List.finRange N)
  · rename_i hfull
    apply transaction_bounds N d _ _ _ _ _ hcur ?_
      (LemmaComputedChart.computed_chart_count basis N d v _ I hflag)
    rw [LemmaComputedChart.inverse_scan_count basis _ _ _ _ I hflag]
    apply le_trans (List.length_filter_le _ _)
    simpa only [List.length_finRange] using List.length_filter_le
      (fun i : Fin N => decide ((fun k : Fin current.1 => ∑ l, v i l*current.2.1 l k) ≠ 0)) (List.finRange N)

#print axioms stage_counts


end LemmaComputedStageCounts


namespace LemmaStageCalls
lemma all_stage_inverse_totals
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (R C k : ℕ)
    (program : List (Option ((Fin (R+1) × Bool × ℕ) ⊕ (Fin (R+1) × ℕ × ℕ × ℕ))))
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (O : (n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
    (E : (n q precision : ℕ) → (Fin n → Fin q → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) →
      (Fin q → ℚ) → ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ)
    (hspec : LemmaComputedChart.InverseSpec R C k program I)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (state : Finset (Fin N) × (Fin d → ℚ))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ))
 :
    let transactions := (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2
    let inverses := transactions.filter (fun t => decide (t.1 = 0))
    let L : ℕ := 10^6*(S+3)^4
    (inverses.map (fun t => t.2.2.2)).sum ≤ (3*N+2*d+4)*C*(L+1)^k ∧
      (inverses.map (fun t => t.2.2.1.length)).sum ≤ (3*N+2*d+4)*(L+C*(L+1)^k) := by
  classical
  let transactions := (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2
  let inverses := transactions.filter (fun t => decide (t.1 = 0))
  let L : ℕ := 10^6*(S+3)^4
  have hb := all_stage_inverse_calls analytic bits basis auxiliary R C k program I O E hspec
    N d S Q p a v lambda state hS hd hQ hQb ha hv
  have hcount := (LemmaComputedStageCounts.stage_counts basis N d S p v lambda I O E
    (fun m A => (hspec m A).1) state).2.1
  change inverses.length ≤ 3*N+2*d+4 at hcount
  have htime : ∀ t ∈ inverses, t.2.2.2 ≤ C*(L+1)^k := by
    intro t ht
    obtain ⟨hm,hflag⟩ := List.mem_filter.mp ht
    exact (hb t hm (of_decide_eq_true hflag)).2.2.1
  have hwidth : ∀ t ∈ inverses, t.2.2.1.length ≤ L+C*(L+1)^k := by
    intro t ht
    obtain ⟨hm,hflag⟩ := List.mem_filter.mp ht
    exact (hb t hm (of_decide_eq_true hflag)).2.2.2
  constructor
  · have hh := List.sum_le_length_nsmul (inverses.map (fun t => t.2.2.2)) (C*(L+1)^k) (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact htime t ht)
    have hs : (inverses.map (fun t => t.2.2.2)).sum ≤ inverses.length*(C*(L+1)^k) := by
      simpa [List.length_map,nsmul_eq_mul] using hh
    exact hs.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (C*(L+1)^k) hcount)
  · have hh := List.sum_le_length_nsmul (inverses.map (fun t => t.2.2.1.length)) (L+C*(L+1)^k) (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact hwidth t ht)
    have hs : (inverses.map (fun t => t.2.2.1.length)).sum ≤ inverses.length*(L+C*(L+1)^k) := by
      simpa [List.length_map,nsmul_eq_mul] using hh
    exact hs.trans (Nat.mul_le_mul_right (L+C*(L+1)^k) hcount)

#print axioms all_stage_inverse_totals

lemma packet_member_height (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (header : List ℕ) (integers : List ℤ) (rationals : List ℚ) (r : ℚ) (hr : r ∈ rationals) :
    let L := (Conway.Shared.convexBinaryCodec header integers rationals).length
    r.num.natAbs ≤ 2^(2*L) ∧ r.den ≤ 2^L := by
  obtain ⟨D,hD,hDb,hrepr⟩ := analytic.2.2.2.1 header integers rationals
  obtain ⟨a,ha,heq⟩ := hrepr r hr
  have hh := LemmaComputedChart.reduced D a r hD heq
  exact ⟨hh.1.trans ha,hh.2.trans hDb⟩

lemma inverse_reply_entry_height (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (m W : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hword : (LemmaComputedChart.inverseTransaction I m A).2.1.length ≤ W) :
    ∀ i j, ((I m A).2.1 i j).num.natAbs ≤ 2^(2*W) ∧ ((I m A).2.1 i j).den ≤ 2^(2*W) := by
  intro i j
  have hm : (I m A).2.1 i j ∈ ((List.finRange m).flatMap
      (fun k => (List.finRange m).map ((I m A).2.1 k))) := by
    apply List.mem_flatMap.mpr
    exact ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
  have hh := packet_member_height analytic [if (I m A).1 then 1 else 0,m] [] _ _ hm
  have hw : (Conway.Shared.convexBinaryCodec [if (I m A).1 then 1 else 0,m] []
      ((List.finRange m).flatMap (fun k => (List.finRange m).map ((I m A).2.1 k)))).length ≤ W := hword
  exact ⟨hh.1.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    hh.2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

lemma inverse_product_prefix_heights
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (m q H W : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (F : Matrix (Fin m) (Fin q) ℚ)
    (hword : (LemmaComputedChart.inverseTransaction I m A).2.1.length ≤ W)
    (hF : ∀ i j, (F i j).num.natAbs ≤ 2^H ∧ (F i j).den ≤ 2^H) :
    ∀ (i : Fin m) (j : Fin q) (t : ℕ), t ≤ m →
      let partialSum := (((List.finRange m).map (fun k => (I m A).2.1 i k*F k j)).take t).sum
      partialSum.num.natAbs ≤ 2^((2*(2*W+H)+2)*(m+1)) ∧
        partialSum.den ≤ 2^((2*(2*W+H)+2)*(m+1)) := by
  have hI := inverse_reply_entry_height analytic I m W A hword
  intro i j t ht
  apply auxiliary.2.2 m (2*W+H) ((I m A).2.1 i) (fun k => F k j) ?_ ?_ t ht
  · intro k
    exact ⟨(hI i k).1.trans (Nat.pow_le_pow_right (by omega) (by omega)),
      (hI i k).2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
  · intro k
    exact ⟨(hF k j).1.trans (Nat.pow_le_pow_right (by omega) (by omega)),
      (hF k j).2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

#print axioms packet_member_height
#print axioms inverse_reply_entry_height
#print axioms inverse_product_prefix_heights

end LemmaStageCalls



open scoped BigOperators
set_option maxHeartbeats 3000000

namespace LemmaCanonicalActiveDomain

lemma freeRowsTransposeSurjective (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ)
    (free : Fin q → Fin d)
    (hfree : ∀ i k, K (free i) k = if i = k then 1 else 0) :
    Function.Surjective K.transpose.mulVec := by
  classical
  intro y
  let x : Fin d → ℝ := fun i => ∑ t : Fin q, if i = free t then y t else 0
  refine ⟨x, ?_⟩
  funext k
  change (∑ i : Fin d, K i k * ∑ t : Fin q, if i = free t then y t else 0) = y k
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm (t : Fin q) :
      (∑ i : Fin d, K i k * (if i = free t then y t else 0)) = K (free t) k * y t := by
    simp [mul_ite]
  simp_rw [hterm, hfree]
  simp

lemma freeRowsProjectionInterior (N d q : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin d) (Fin q) ℝ) (free : Fin q → Fin d)
    (hfree : ∀ i k, K (free i) k = if i = k then 1 else 0)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range v))) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (K.transpose.mulVec (fun k => v i k))))) := by
  classical
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) :=
    { toFun := fun x => WithLp.toLp 2 (K.transpose.mulVec (fun k => x k))
      map_add' := by
        intro x y
        ext k
        change (∑ i, K i k * (x i + y i)) = (∑ i, K i k * x i) + ∑ i, K i k * y i
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext k
        change (∑ i, K i k * (c * x i)) = c * ∑ i, K i k * x i
        simp_rw [mul_left_comm (K _ k) c]
        rw [Finset.mul_sum] }
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := freeRowsTransposeSurjective d q K free hfree (fun k => y k)
    refine ⟨WithLp.toLp 2 x, ?_⟩
    exact congrArg (WithLp.toLp 2) hx
  have hopen : IsOpenMap L := L.toContinuousLinearMap.isOpenMap hsurj
  have hImage : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (L '' convexHull ℝ (Set.range v)) := by
    apply hopen.image_interior_subset _
    exact ⟨0, hzero, L.map_zero⟩
  have hRange : L '' Set.range v = Set.range (fun i => L (v i)) := by
    ext y
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨v i, Set.mem_range_self i, rfl⟩
  rw [L.image_convexHull, hRange] at hImage
  exact hImage

lemma canonicalProjectedInterior (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ)))))) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))))) := by
  classical
  rcases chart with ⟨r, rows, pivot, free, hrq, hrowsInj, hrows, hspan,
    hp, hf, hdisj, hcover, hC, hkp, hkf, hP⟩
  let KR : Matrix (Fin d) (Fin q) ℝ := fun i k => (K i k : ℝ)
  have hkfR (i k : Fin q) : KR (free i) k = if i = k then 1 else 0 := by
    dsimp only [KR]
    rw [hkf]
    split_ifs <;> norm_num
  have hh := freeRowsProjectionInterior N d q
    (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) KR free hkfR hzero
  convert hh using 1
  congr 3
  funext i
  ext k
  change ((∑ l, v i l * K l k : ℚ) : ℝ) = ∑ l, (K l k : ℝ) * (v i l : ℝ)
  push_cast
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma deleteZeroRowsInterior
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N q : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin q)) (hq : 0 < q)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (Set.range h))) :
    (∃ i, h i ≠ 0) ∧
    (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (h '' {i | h i ≠ 0})) := by
  classical
  rcases accuracy with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rest⟩
  obtain ⟨prob, hpos, hsum, hmoment⟩ := a1 N q h hzero
  have hHullSpan : convexHull ℝ (Set.range h) ⊆
      (Submodule.span ℝ (Set.range h) : Set (EuclideanSpace ℝ (Fin q))) :=
    convexHull_min Submodule.subset_span (Submodule.convex _)
  have hspan : Submodule.span ℝ (Set.range h) = ⊤ :=
    (Submodule.span ℝ (Set.range h)).eq_top_of_nonempty_interior'
      ⟨0, interior_mono hHullSpan hzero⟩
  have hactive := a11 N q h prob hq hpos hsum hmoment hspan
  refine ⟨?_, hactive⟩
  by_contra hh
  push_neg at hh
  have hempty : h '' {i | h i ≠ 0} = ∅ := by
    ext y
    simp [hh]
  rw [hempty, convexHull_empty, interior_empty] at hactive
  exact hactive

lemma canonicalActiveDomain
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hq : 0 < q)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ)))))) :
    let h : Fin N → EuclideanSpace ℝ (Fin q) :=
      fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))
    (∃ i, h i ≠ 0) ∧
    (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (h '' {i | h i ≠ 0})) := by
  exact deleteZeroRowsInterior accuracy N q _ hq
    (canonicalProjectedInterior N d q v J K P chart hzero)

#print axioms freeRowsTransposeSurjective
#print axioms freeRowsProjectionInterior
#print axioms canonicalProjectedInterior
#print axioms deleteZeroRowsInterior
#print axioms canonicalActiveDomain

end LemmaCanonicalActiveDomain

set_option maxHeartbeats 3000000
open scoped BigOperators

set_option maxHeartbeats 3000000
open scoped BigOperators

namespace LemmaComputedStage

lemma functionInteriorOfEuclidean (n q : ℕ) (h : Fin n → Fin q → ℝ)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (h i))))) :
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range h)) := by
  classical
  let e : EuclideanSpace ℝ (Fin q) ≃L[ℝ] (Fin q → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => ℝ)
  have hhull : e '' convexHull ℝ (Set.range (fun i => WithLp.toLp 2 (h i))) =
      convexHull ℝ (Set.range h) := by
    change e.toLinearMap '' convexHull ℝ _ = _
    rw [LinearMap.image_convexHull]
    congr 1
    ext y
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨WithLp.toLp 2 (h i), ⟨i, rfl⟩, rfl⟩
  rw [← hhull]
  change (0 : Fin q → ℝ) ∈ interior (e.toHomeomorph ''
    convexHull ℝ (Set.range (fun i => WithLp.toLp 2 (h i))))
  rw [← e.toHomeomorph.image_interior]
  exact ⟨0, hzero, rfl⟩


end LemmaComputedStage

namespace LemmaComputedStage

lemma actual_active_domain
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hq : 0 < q)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ)))))) :
    let projected : Fin N → Fin q → ℚ := fun i k => ∑ l, v i l*K l k
    let activeList := (List.finRange N).filter (fun i => decide (projected i ≠ 0))
    0 < activeList.length ∧ Function.Injective activeList.get ∧
      (∀ i, (∃ j, activeList.get j = i) ↔ projected i ≠ 0) ∧
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun j k => (projected (activeList.get j) k : ℝ)))) := by
  classical
  let projected : Fin N → Fin q → ℚ := fun i k => ∑ l, v i l*K l k
  let he : Fin N → EuclideanSpace ℝ (Fin q) :=
    fun i => WithLp.toLp 2 (fun k => (projected i k : ℝ))
  let activeList := (List.finRange N).filter (fun i => decide (projected i ≠ 0))
  have hd := LemmaCanonicalActiveDomain.canonicalActiveDomain accuracy N d q v J K P chart hq hzero
  have hz (i : Fin N) : he i = 0 ↔ projected i = 0 := by
    constructor
    · intro hh
      funext k
      have hk := congrArg (fun y : EuclideanSpace ℝ (Fin q) => y k) hh
      change (projected i k : ℝ) = 0 at hk
      exact_mod_cast hk
    · intro hh
      ext k
      change (projected i k : ℝ) = 0
      exact_mod_cast congrFun hh k
  have hactive (i : Fin N) : (∃ j, activeList.get j = i) ↔ projected i ≠ 0 := by
    constructor
    · rintro ⟨j,rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp (List.get_mem activeList j)).2
    · intro hi
      exact List.mem_iff_get.mp (by simp [activeList,hi])
  have hn : 0 < activeList.length := by
    obtain ⟨i,hi⟩ := hd.1
    obtain ⟨j,hj⟩ := (hactive i).mpr (fun hh => hi ((hz i).mpr hh))
    exact lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  have hinj : Function.Injective activeList.get := ((List.nodup_finRange N).filter _).injective_get
  have hrange : Set.range (fun j => he (activeList.get j)) = he '' {i | he i ≠ 0} := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨activeList.get j,fun hh => (hactive _).mp ⟨j,rfl⟩ ((hz _).mp hh),rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := (hactive i).mpr (fun hh => hi ((hz i).mpr hh))
      exact ⟨j,congrArg he hj⟩
  refine ⟨hn,hinj,hactive,?_⟩
  apply functionInteriorOfEuclidean
  change (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (Set.range
    (fun j => he (activeList.get j))))
  rw [hrange]
  exact hd.2


end LemmaComputedStage

namespace LemmaPrimaryCalls

abbrev InvResponse := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
  Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
abbrev ObjResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
abbrev EvalResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
  ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ
abbrev Program (R : ℕ) := List (Option ((Fin (R+1) × Bool × ℕ) ⊕
  (Fin (R+1) × ℕ × ℕ × ℕ)))
abbrev Transaction := List Bool × List Bool × ℕ
abbrev Tagged := Fin 3 × Transaction

-- These are precisely the run/time/full-output projections of L16, not
-- additional contracts. Their application to the actual stage is below.
def ObjectiveRunSpec (R C k : ℕ) (program : Program R) (O : ObjResponse) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range (fun i j => (h i j : ℝ)))) →
    let answer := O n q precision h weights shift
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)
    let output := Conway.Shared.convexBinaryCodec [q] [] (List.ofFn answer.1)
    Conway.Shared.convexBitRuns R program input output answer.2 ∧
      answer.2 ≤ C*(input.length+precision+1)^k ∧
      output.length ≤ input.length+C*(input.length+precision+1)^k

def EvaluationRunSpec (R C k : ℕ) (program : Program R) (E : EvalResponse) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ)
      (z : Fin q → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    let answer := E n q precision h weights shift z
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
    let output := Conway.Shared.convexBinaryCodec [q+1,n] []
      (answer.1 :: (List.ofFn answer.2.1 ++ List.ofFn answer.2.2.1))
    Conway.Shared.convexBitRuns R program input output answer.2.2.2 ∧
      answer.2.2.2 ≤ C*(input.length+precision+1)^k ∧
      output.length ≤ input.length+C*(input.length+precision+1)^k

def CallBound (R C k L P : ℕ) (program : Program R) (t : Transaction) : Prop :=
  Conway.Shared.convexBitRuns R program t.1 t.2.1 t.2.2 ∧
    t.1.length ≤ L ∧ t.2.2 ≤ C*(L+P+1)^k ∧
    t.2.1.length ≤ L+C*(L+P+1)^k

def ListBound (Ro Co ko Re Ce ke L P : ℕ) (po : Program Ro) (pe : Program Re)
    (xs : List Tagged) : Prop :=
  ∀ t ∈ xs,
    (t.1 = 1 → CallBound Ro Co ko L P po t.2) ∧
    (t.1 = 2 → CallBound Re Ce ke L P pe t.2)

lemma bound_mono (R C k L P precision : ℕ) (program : Program R)
    (t : Transaction)
    (hrun : Conway.Shared.convexBitRuns R program t.1 t.2.1 t.2.2)
    (htime : t.2.2 ≤ C*(t.1.length+precision+1)^k)
    (hwidth : t.2.1.length ≤ t.1.length+C*(t.1.length+precision+1)^k)
    (hinput : t.1.length ≤ L) (hprecision : precision ≤ P) :
    CallBound R C k L P program t := by
  have hm : C*(t.1.length+precision+1)^k ≤ C*(L+P+1)^k :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) k)
  exact ⟨hrun,hinput,htime.trans hm,hwidth.trans (Nat.add_le_add hinput hm)⟩

lemma inverse_list (Ro Co ko Re Ce ke L P : ℕ) (po : Program Ro) (pe : Program Re)
    (xs : List Transaction) :
    ListBound Ro Co ko Re Ce ke L P po pe (xs.map (fun t => ((0 : Fin 3),t))) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  constructor <;> intro hh <;> norm_num at hh

lemma append_bound (Ro Co ko Re Ce ke L P : ℕ) (po : Program Ro) (pe : Program Re)
    (xs ys : List Tagged)
    (hx : ListBound Ro Co ko Re Ce ke L P po pe xs)
    (hy : ListBound Ro Co ko Re Ce ke L P po pe ys) :
    ListBound Ro Co ko Re Ce ke L P po pe (xs++ys) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact hx t ht
  · exact hy t ht

lemma primary_pair (Ro Co ko Re Ce ke L P : ℕ) (po : Program Ro) (pe : Program Re)
    (o e : Transaction)
    (ho : CallBound Ro Co ko L P po o) (he : CallBound Re Ce ke L P pe e) :
    ListBound Ro Co ko Re Ce ke L P po pe [((1 : Fin 3),o),((2 : Fin 3),e)] := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨fun _ => ho,fun hh => by norm_num at hh⟩
  · exact ⟨fun hh => by norm_num at hh,fun _ => he⟩

lemma all_stage_primary_calls
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (Ro Co ko Re Ce ke : ℕ) (po : Program Ro) (pe : Program Re)
    (N d S p L : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (hO : ObjectiveRunSpec Ro Co ko po O) (hE : EvaluationRunSpec Re Ce ke pe E)
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ))
    (chart : let current := Conway.Shared.convexComputedNormalChartData N d v state.1 I
      Conway.Shared.convexCanonicalNormalChart N d current.1 v state.1 current.2.1 current.2.2.1)
    (hinputs : ∀ word ∈ (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.1,
      word.length ≤ L) :
    let P := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
    ListBound Ro Co ko Re Ce ke L P po pe
      (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2 := by
  classical
  let result := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state
  let J := state.1
  let x := state.2
  let current := Conway.Shared.convexComputedNormalChartData N d v J I
  let q := current.1
  let K := current.2.1
  let P := current.2.2.1
  change Conway.Shared.convexCanonicalNormalChart N d q v J K P at chart
  by_cases hq : q = 0
  · have hqData := hq
    dsimp only [q,current,J] at hqData
    dsimp only [Conway.Shared.convexComputedRecursiveStageData]
    rw [if_pos hqData]
    exact inverse_list _ _ _ _ _ _ _ _ po pe _
  · have hqData := hq
    dsimp only [q,current,J] at hqData
    let B : ℕ := 1000*(S+1)^4
    let pOBJ : ℕ := 2*(p+S+3)+8*B+4*S+32
    let pEVAL : ℕ := 2*B+S+8
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    let projected : Fin N → Fin q → ℚ := fun i k => ∑ l, v i l*K l k
    let activeList := (List.finRange N).filter (fun i => decide (projected i ≠ 0))
    let n := activeList.length
    let active : Fin n → Fin N := activeList.get
    let h : Fin n → Fin q → ℚ := fun i => projected (active i)
    let weights : Fin n → ℚ := fun i => lambda (active i)
    let shift : Fin n → ℚ := fun i => ∑ l, v (active i) l*x l
    have hd := LemmaComputedStage.actual_active_domain accuracy N d q v J K P chart (by omega) hzero
    have hn : 0 < n := hd.1
    have hweights (i : Fin n) : 0 < weights i := hlambda (active i)
    let rawAnswer := O n q pOBJ h weights shift
    let numerator : Fin q → ℤ := fun k => Int.floor (rawAnswer.1 k*(2 : ℚ)^F)
    let rounded : Fin q → ℚ := fun k => (numerator k : ℚ)/(2 : ℚ)^F
    let evaluationAnswer := E n q pEVAL h weights shift rounded
    let approximate := evaluationAnswer.2.2.1
    let tau : ℚ := 1/(64*(n : ℚ)*(2 : ℚ)^(2*B))
    let H := Finset.univ.filter (fun i : Fin n => 3*tau/2 ≤ approximate i)
    let augmented : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1 (h i)
    let heavySource := (List.finRange n).filter (fun i => decide (i ∈ H))
    let rankData := Conway.Shared.convexGreedyInverseBasisData n (q+1) augmented heavySource I
    let objectiveInput := Conway.Shared.convexBinaryCodec [n,q,pOBJ] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)
    let evaluationInput := Conway.Shared.convexBinaryCodec [n,q,pEVAL] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn rounded)
    let objectiveOutput := Conway.Shared.convexBinaryCodec [q] [] (List.ofFn rawAnswer.1)
    let evaluationOutput := Conway.Shared.convexBinaryCodec [q+1,n] []
      (evaluationAnswer.1 :: (List.ofFn evaluationAnswer.2.1 ++ List.ofFn approximate))
    let ot : Transaction := (objectiveInput,objectiveOutput,rawAnswer.2)
    let et : Transaction := (evaluationInput,evaluationOutput,evaluationAnswer.2.2.2)
    have hqueries : result.2.1 = [objectiveInput,evaluationInput] := by
      dsimp only [result,Conway.Shared.convexComputedRecursiveStageData]
      rw [if_neg hqData]
      split_ifs <;> rfl
    have hoinput : objectiveInput.length ≤ L := hinputs objectiveInput (by rw [hqueries]; simp)
    have heinput : evaluationInput.length ≤ L := hinputs evaluationInput (by rw [hqueries]; simp)
    have hop := hO n q pOBJ h weights shift hn hweights hd.2.2.2
    have hep := hE n q pEVAL h weights shift rounded hn hweights
    have hob : CallBound Ro Co ko L pOBJ po ot :=
      bound_mono Ro Co ko L pOBJ pOBJ po ot hop.1 hop.2.1 hop.2.2 hoinput le_rfl
    have heb : CallBound Re Ce ke L pOBJ pe et :=
      bound_mono Re Ce ke L pOBJ pEVAL pe et hep.1 hep.2.1 hep.2.2 heinput (by dsimp [pEVAL,pOBJ]; omega)
    let chartTransactions := current.2.2.2.2.2.2.map (fun t => ((0 : Fin 3),t))
    have hmain : ListBound Ro Co ko Re Ce ke L pOBJ po pe
        (chartTransactions ++ [((1 : Fin 3),ot),((2 : Fin 3),et)] ++
          rankData.2.map (fun t => ((0 : Fin 3),t))) := by
      apply append_bound
      · exact append_bound _ _ _ _ _ _ _ _ _ _ _ _ (inverse_list _ _ _ _ _ _ _ _ _ _ _)
          (primary_pair _ _ _ _ _ _ _ _ _ _ ot et hob heb)
      · exact inverse_list _ _ _ _ _ _ _ _ _ _ _
    change ListBound Ro Co ko Re Ce ke L pOBJ po pe result.2.2
    dsimp only [result,Conway.Shared.convexComputedRecursiveStageData]
    rw [if_neg hqData]
    split_ifs
    · exact hmain
    · exact append_bound _ _ _ _ _ _ _ _ _ _ _ _ hmain (inverse_list _ _ _ _ _ _ _ _ _ _ _)

#print axioms all_stage_primary_calls

lemma fixed_primary_run_specs
    (fixed : Conway.Targets.convexFixedBackendResponses) :
    (∃ (Ro Co ko : ℕ) (po : Program Ro) (O : ObjResponse),
      ObjectiveRunSpec Ro Co ko po O) ∧
    (∃ (Re Ce ke : ℕ) (pe : Program Re) (E : EvalResponse),
      EvaluationRunSpec Re Ce ke pe E) := by
  obtain ⟨Ro,Co,ko,po,O,ho⟩ := fixed.2.1
  obtain ⟨Re,Ce,ke,pe,E,he⟩ := fixed.2.2
  constructor
  · refine ⟨Ro,Co,ko,po,O,?_⟩
    intro n q precision h weights shift hn hw hz
    have hh := ho n q precision h weights shift hn hw hz
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · refine ⟨Re,Ce,ke,pe,E,?_⟩
    intro n q precision h weights shift z hn hw
    have hh := he n q precision h weights shift z hn hw
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

lemma one_tag_totals (R C k L P : ℕ) (program : Program R)
    (xs : List Tagged) (tag : Fin 3)
    (hcount : (xs.filter (fun t => decide (t.1 = tag))).length ≤ 1)
    (hb : ∀ t ∈ xs, t.1 = tag → CallBound R C k L P program t.2) :
    ((xs.filter (fun t => decide (t.1 = tag))).map (fun t => t.2.2.2)).sum ≤ C*(L+P+1)^k ∧
    ((xs.filter (fun t => decide (t.1 = tag))).map (fun t => t.2.2.1.length)).sum ≤ L+C*(L+P+1)^k := by
  let ys := xs.filter (fun t => decide (t.1 = tag))
  have htime : ∀ t ∈ ys, t.2.2.2 ≤ C*(L+P+1)^k := by
    intro t ht
    obtain ⟨hm,hflag⟩ := List.mem_filter.mp ht
    exact (hb t hm (of_decide_eq_true hflag)).2.2.1
  have hwidth : ∀ t ∈ ys, t.2.2.1.length ≤ L+C*(L+P+1)^k := by
    intro t ht
    obtain ⟨hm,hflag⟩ := List.mem_filter.mp ht
    exact (hb t hm (of_decide_eq_true hflag)).2.2.2
  constructor
  · have hh := List.sum_le_length_nsmul (ys.map (fun t => t.2.2.2)) (C*(L+P+1)^k) (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact htime t ht)
    have hs : (ys.map (fun t => t.2.2.2)).sum ≤ ys.length*(C*(L+P+1)^k) := by
      simpa [List.length_map,nsmul_eq_mul] using hh
    exact hs.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (C*(L+P+1)^k) hcount)
  · have hh := List.sum_le_length_nsmul (ys.map (fun t => t.2.2.1.length)) (L+C*(L+P+1)^k) (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact hwidth t ht)
    have hs : (ys.map (fun t => t.2.2.1.length)).sum ≤ ys.length*(L+C*(L+P+1)^k) := by
      simpa [List.length_map,nsmul_eq_mul] using hh
    exact hs.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (L+C*(L+P+1)^k) hcount)

#print axioms fixed_primary_run_specs
#print axioms one_tag_totals

-- Eliminate the chart premise using registered L19 for this very callback.
-- The remaining input-length premise is the one supplied by L15 once the
-- actual completed computed trace has been bound to the chosen fuel loop.
lemma normalized_stage_primary_calls
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (charts : Conway.Targets.convexComputedNormalChartAndCalls)
    (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
    (pi : Program Ri) (po : Program Ro) (pe : Program Re)
    (N d S Q p L : ℕ) (a : Fin N → Fin d → ℤ)
    (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (hI : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
      let answer := I m A
      let input := Conway.Shared.convexBinaryCodec [m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
      let output := Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i)))
      (answer.1 = true ↔ A.det ≠ 0) ∧ answer.2.1 = A⁻¹ ∧
      Conway.Shared.convexBitRuns Ri pi input output answer.2.2 ∧
      answer.2.2 ≤ Ci*(input.length+1)^ki)
    (hO : ObjectiveRunSpec Ro Co ko po O) (hE : EvaluationRunSpec Re Ce ke pe E)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ))
    (hinputs : ∀ word ∈ (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.1,
      word.length ≤ L) :
    let precisionCap := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
    ListBound Ro Co ko Re Ce ke L precisionCap po pe
      (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2 := by
  have hc := charts Ri Ci ki pi I hI N d S Q a v state.1 hS hN hd hQ hQb ha hv
  exact all_stage_primary_calls accuracy Ro Co ko Re Ce ke po pe N d S p L v lambda I O E
    hO hE hlambda hzero state hc.1 hinputs

#print axioms normalized_stage_primary_calls

end LemmaPrimaryCalls

namespace LemmaAllBackendCalls

open LemmaPrimaryCalls

lemma all_stage_backend_totals
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (charts : Conway.Targets.convexComputedNormalChartAndCalls)
    (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
    (pi : Program Ri) (po : Program Ro) (pe : Program Re)
    (N d S Q p L : ℕ) (a : Fin N → Fin d → ℤ)
    (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (hI : LemmaComputedChart.InverseSpec Ri Ci ki pi I)
    (hO : ObjectiveRunSpec Ro Co ko po O) (hE : EvaluationRunSpec Re Ce ke pe E)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ))
    (hinputs : ∀ word ∈ (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.1,
      word.length ≤ L) :
    let transactions := (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2
    let A : ℕ := 10^6*(S+3)^4
    let P : ℕ := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
    let cap : ℕ := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
    (∀ t ∈ transactions,
      t.2.1.length ≤ A+L ∧ t.2.2.2 ≤ cap ∧ t.2.2.1.length ≤ A+L+cap) ∧
    (transactions.map (fun t => t.2.2.2)).sum ≤ (3*N+2*d+6)*cap ∧
    (transactions.map (fun t => t.2.2.1.length)).sum ≤ (3*N+2*d+6)*(A+L+cap) := by
  classical
  let transactions := (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).2.2
  let A : ℕ := 10^6*(S+3)^4
  let P : ℕ := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
  let cap : ℕ := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
  have hi := LemmaStageCalls.all_stage_inverse_calls analytic bits basis auxiliary
    Ri Ci ki pi I O E hI N d S Q p a v lambda state hS hd hQ hQb ha hv
  have hp := LemmaPrimaryCalls.normalized_stage_primary_calls accuracy charts
    Ri Ci ki Ro Co ko Re Ce ke pi po pe N d S Q p L a v lambda I O E hI hO hE
    hS hN hd hQ hQb ha hv hlambda hzero state hinputs
  have hcount := (LemmaComputedStageCounts.stage_counts basis N d S p v lambda I O E
    (fun m M => (hI m M).1) state).1
  change transactions.length ≤ 3*N+2*d+6 at hcount
  have hb : ∀ t ∈ transactions,
      t.2.1.length ≤ A+L ∧ t.2.2.2 ≤ cap ∧ t.2.2.1.length ≤ A+L+cap := by
    intro t ht
    have htag : t.1 = 0 ∨ t.1 = 1 ∨ t.1 = 2 := by omega
    rcases htag with hz | ho | he
    · have hh := hi t ht hz
      have hin := hh.2.1
      have htime := hh.2.2.1
      have hwidth := hh.2.2.2
      change t.2.1.length ≤ A at hin
      change t.2.2.2 ≤ Ci*(A+1)^ki at htime
      change t.2.2.1.length ≤ A+Ci*(A+1)^ki at hwidth
      dsimp only [cap]
      exact ⟨by omega,by omega,by omega⟩
    · have hh := (hp t ht).1 ho
      have hin := hh.2.1
      have htime := hh.2.2.1
      have hwidth := hh.2.2.2
      change t.2.2.2 ≤ Co*(L+P+1)^ko at htime
      change t.2.2.1.length ≤ L+Co*(L+P+1)^ko at hwidth
      dsimp only [cap]
      exact ⟨by omega,by omega,by omega⟩
    · have hh := (hp t ht).2 he
      have hin := hh.2.1
      have htime := hh.2.2.1
      have hwidth := hh.2.2.2
      change t.2.2.2 ≤ Ce*(L+P+1)^ke at htime
      change t.2.2.1.length ≤ L+Ce*(L+P+1)^ke at hwidth
      dsimp only [cap]
      exact ⟨by omega,by omega,by omega⟩
  refine ⟨hb,?_,?_⟩
  · have hh := List.sum_le_length_nsmul (transactions.map (fun t => t.2.2.2)) cap (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact (hb t ht).2.1)
    have hs : (transactions.map (fun t => t.2.2.2)).sum ≤ transactions.length*cap := by
      simpa [List.length_map,nsmul_eq_mul] using hh
    exact hs.trans (Nat.mul_le_mul_right cap hcount)
  · have hh := List.sum_le_length_nsmul (transactions.map (fun t => t.2.2.1.length)) (A+L+cap) (by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact (hb t ht).2.2)
    have hs : (transactions.map (fun t => t.2.2.1.length)).sum ≤ transactions.length*(A+L+cap) := by
      simpa [List.length_map,nsmul_eq_mul] using hh
    exact hs.trans (Nat.mul_le_mul_right (A+L+cap) hcount)

#print axioms all_stage_backend_totals

end LemmaAllBackendCalls


set_option maxHeartbeats 3000000
open scoped BigOperators

namespace LemmaChosenRecursion

variable {State Output Query Transaction : Type}

def loop (step : State → (State ⊕ Output) × Query × List Transaction)
    (fuel : ℕ) (initial : State) :
    Option (Output × List State × List Query × List Transaction) :=
  Nat.rec (motive := fun _ => State → Option
      (Output × List State × List Query × List Transaction))
    (fun _ => none)
    (fun _ previous state =>
      let stage := step state
      match stage.1 with
      | Sum.inr terminal => some (terminal,[state],[stage.2.1],stage.2.2)
      | Sum.inl next =>
        match previous next with
        | none => none
        | some result => some (result.1,state :: result.2.1,
            stage.2.1 :: result.2.2.1,stage.2.2 ++ result.2.2.2))
    fuel initial

@[simp] lemma loop_zero (step : State → (State ⊕ Output) × Query × List Transaction)
    (state : State) : loop step 0 state = none := rfl

lemma loop_succ (step : State → (State ⊕ Output) × Query × List Transaction)
    (fuel : ℕ) (state : State) :
    loop step (fuel+1) state =
      match (step state).1 with
      | Sum.inr terminal => some (terminal,[state],[(step state).2.1],(step state).2.2)
      | Sum.inl next =>
        match loop step fuel next with
        | none => none
        | some result => some (result.1,state :: result.2.1,
            (step state).2.1 :: result.2.2.1,(step state).2.2 ++ result.2.2.2) := rfl

lemma failure_prefix (step : State → (State ⊕ Output) × Query × List Transaction)
    (fuel : ℕ) (initial : State) (hf : loop step fuel initial = none) :
    ∃ states : Fin (fuel+1) → State,
      states 0 = initial ∧
      ∀ i : Fin fuel, (step (states i.castSucc)).1 = Sum.inl (states i.succ) := by
  induction fuel generalizing initial with
  | zero =>
    exact ⟨fun _ => initial,rfl,fun i => Fin.elim0 i⟩
  | succ fuel ih =>
    cases hs : (step initial).1 with
    | inr terminal => simp only [loop_succ,hs] at hf; contradiction
    | inl next =>
      have hprev : loop step fuel next = none := by
        cases hp : loop step fuel next with
        | none => rfl
        | some result => simp only [loop_succ,hs,hp] at hf; contradiction
      obtain ⟨states,hzero,hsteps⟩ := ih next hprev
      refine ⟨Fin.cons initial states,rfl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hzero] using hs
      · simpa using hsteps j

lemma successful_execution
    (step : State → (State ⊕ Output) × Query × List Transaction)
    (bound : ℕ) (hbound : ∀ state, (step state).2.2.length ≤ bound)
    (fuel : ℕ) (initial : State) (hn : loop step fuel initial ≠ none) :
    ∃ (T : ℕ) (states : Fin (T+1) → State) (queries : Fin (T+1) → Query)
        (terminal : Output) (transactions : List Transaction),
      loop step fuel initial = some (terminal,List.ofFn states,List.ofFn queries,transactions) ∧
      T < fuel ∧ states 0 = initial ∧
      (∀ i : Fin T, (step (states i.castSucc)).1 = Sum.inl (states i.succ)) ∧
      (step (states (Fin.last T))).1 = Sum.inr terminal ∧
      (∀ i, (step (states i)).2.1 = queries i) ∧
      transactions.length ≤ fuel*bound ∧
      transactions = (List.ofFn (fun i => (step (states i)).2.2)).flatten := by
  induction fuel generalizing initial with
  | zero => exact False.elim (hn rfl)
  | succ fuel ih =>
    cases hs : (step initial).1 with
    | inr terminal =>
      refine ⟨0,(fun _ => initial),(fun _ => (step initial).2.1),terminal,
        (step initial).2.2,?_,by omega,rfl,(fun i => Fin.elim0 i),hs,(fun _ => rfl),?_,?_⟩
      · rw [loop_succ,hs]
        simp
      · exact (hbound initial).trans (by nlinarith)
      · simp
    | inl next =>
      have hprev : loop step fuel next ≠ none := by
        intro hp
        apply hn
        simp only [loop_succ,hs,hp]
      obtain ⟨T,states,queries,terminal,transactions,hcall,hT,hzero,hsteps,hterminal,hqueries,htx,htxEq⟩ :=
        ih next hprev
      refine ⟨T+1,Fin.cons initial states,Fin.cons (step initial).2.1 queries,terminal,
        (step initial).2.2 ++ transactions,?_,by omega,rfl,?_,?_,?_,?_,?_⟩
      · simp only [loop_succ,hs,hcall,List.ofFn_cons]
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hzero] using hs
        · simpa using hsteps j
      · simpa using hterminal
      · intro i
        refine Fin.cases rfl (fun j => ?_) i
        simpa using hqueries j
      · rw [List.length_append]
        calc
          _ ≤ bound+fuel*bound := Nat.add_le_add (hbound initial) htx
          _ = (fuel+1)*bound := by ring
      · have heq : (fun i : Fin (T+2) => (step ((Fin.cons initial states : Fin (T+2) → State) i)).2.2) =
            Fin.cons (step initial).2.2 (fun i => (step (states i)).2.2) := by
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          rfl
        rw [heq,List.ofFn_cons,List.flatten_cons,← htxEq]

#print axioms failure_prefix
#print axioms successful_execution

abbrev InvResponse := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
  Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
abbrev ObjResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
abbrev EvalResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
  ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ

lemma concrete_loop (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (fuel : ℕ) (state : Finset (Fin N) × (Fin d → ℚ)) :
    loop (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E) fuel state =
      Conway.Shared.convexComputedRecursionData N d S p v lambda I O E fuel state := by
  simp (config := { zetaHave := true }) only [loop,Conway.Shared.convexComputedRecursionData]
  let St := Finset (Fin N) × (Fin d → ℚ)
  let Res := (Fin d → ℚ) × List St × List (List (List Bool)) ×
    List (Fin 3 × (List Bool × List Bool × ℕ))
  apply congrArg (fun update : ℕ → (St → Option Res) → St → Option Res =>
    Nat.rec (motive := fun _ => St → Option Res) (fun _ => none) update fuel state)
  funext n previous state
  cases hs : (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state).1 with
  | inr terminal => rfl
  | inl next =>
    dsimp only
    cases previous next <;> rfl

#print axioms concrete_loop

end LemmaChosenRecursion

theorem Conway.Proofs.convexComputedRecursionTerminationAndTrace
    (prefixContract : Conway.Targets.convexRecursivePrefixInvariants)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount) :
    Conway.Targets.convexComputedRecursionTerminationAndTrace := by
  intro N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv hlambdaBounds hlambda hzero hI hO hE
  let objectiveOracle := fun n q precision h weights shift => (O n q precision h weights shift).1
  let probabilityOracle := fun n q precision h weights shift z => (E n q precision h weights shift z).2.2.1
  let Step := Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
  let stage := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E
  let initial : Finset (Fin N) × (Fin d → ℚ) := (∅,0)
  have hstage := stages N d S p v lambda I O E hS hNpos hN hd hlambda hzero hI hO hE
  have hs (state : Finset (Fin N) × (Fin d → ℚ)) :
      Step state (stage state).2.1 (stage state).1 := (hstage state).1
  have hcount (state : Finset (Fin N) × (Fin d → ℚ)) :
      (stage state).2.2.length ≤ 3*N+2*d+6 := (hstage state).2.1
  have hnot : LemmaChosenRecursion.loop stage (d+1) initial ≠ none := by
    intro hfail
    obtain ⟨states,hstart,hsteps⟩ := LemmaChosenRecursion.failure_prefix stage (d+1) initial hfail
    let queries : Fin (d+1) → List (List Bool) := fun i => (stage (states i.castSucc)).2.1
    have hrel (i : Fin (d+1)) : Step (states i.castSucc) (queries i) (Sum.inl (states i.succ)) := by
      have hh := hs (states i.castSucc)
      rw [hsteps i] at hh
      exact hh
    have hh := prefixContract N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQ hQb ha hv hlambda hlambdaBounds hzero hO hE
      (d+1) states queries hstart hrel
    have hbad : d+1 ≤ d := hh.1
    omega
  obtain ⟨T,states,queries,terminal,transactions,hcall,hT,hstart,hsteps,hterminal,hqueries,htx,htxEq⟩ :=
    LemmaChosenRecursion.successful_execution stage (3*N+2*d+6) hcount (d+1) initial hnot
  refine ⟨T,states,queries,terminal,transactions,?_,by omega,hstart,?_,?_,htx⟩
  · rw [← LemmaChosenRecursion.concrete_loop N d S p v lambda I O E]
    exact hcall
  · intro i
    have hh := hs (states i.castSucc)
    rw [hsteps i,hqueries i.castSucc] at hh
    exact hh
  · have hh := hs (states (Fin.last T))
    rw [hterminal,hqueries (Fin.last T)] at hh
    exact hh

#print axioms Conway.Proofs.convexComputedRecursionTerminationAndTrace

namespace LemmaChosenTraceSize

lemma actual_chosen_trace_bounds
    (traceSize : Conway.Targets.convexRecursiveTraceAccuracyAndSize)
    (chosen : Conway.Targets.convexComputedRecursionTerminationAndTrace)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount) :
  ∃ C k : ℕ, 0 < C ∧
  ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (O : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
    (E : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
      ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ),
  2 ≤ S → 0 < N → N ≤ S → d ≤ S →
  0 < Q → Q ≤ 2^S →
  (∀ i j, (a i j).natAbs ≤ 2^(3*S)) →
  (∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) →
  (∀ i, (lambda i).num.natAbs ≤ 2^S ∧ (lambda i).den ≤ 2^S) →
  (∀ i, 0 < lambda i) →
  (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
    (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
    ((I m A).1 = true ↔ A.det ≠ 0) ∧
      (I m A).2.1 = A⁻¹) →
  (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
      (Set.range (fun i j => (h i j : ℝ)))) →
    ∀ z : Fin q → ℝ,
      Conway.Shared.convexShiftedObjective n q h weights shift
        (fun j => ((O n q precision h weights shift).1 j : ℝ)) ≤
      Conway.Shared.convexShiftedObjective n q h weights shift z + 1/(2 : ℝ)^precision) →
  (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
      (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    let terms : Fin n → ℝ := fun i => (weights i : ℝ)*Real.exp
      ((shift i : ℝ)+Finset.sum Finset.univ (fun j => (h i j : ℝ)*(z j : ℝ)))
    ∀ i, abs (((E n q precision h weights shift z).2.2.1 i : ℝ)-
      terms i/Finset.sum Finset.univ terms) ≤ 1/(2 : ℝ)^precision) →

  ∃ (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
      (queries : Fin (T+1) → List (List Bool)) (terminal : Fin d → ℚ)
      (transactions : List (Fin 3 × (List Bool × List Bool × ℕ))),
    Conway.Shared.convexComputedRecursionData N d S p v lambda I O E (d+1) (∅,0) =
      some (terminal,List.ofFn states,List.ofFn queries,transactions) ∧
    T ≤ d ∧
    (∀ i, ∀ word ∈ (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E (states i)).2.1,
      word.length ≤ C*(S+p+2)^k) ∧
    (∀ i, (Conway.Shared.convexBinaryCodec ([N,d,p] ++ (states i).1.toList.map (fun j => j.val)) []
      ((List.finRange N).flatMap (fun j => (List.finRange d).map (v j)) ++
        List.ofFn lambda ++ List.ofFn (states i).2)).length ≤ C*(S+p+2)^k) ∧
    (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ C*(S+p+2)^k ∧
    transactions = (List.ofFn (fun i =>
      (Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E (states i)).2.2)).flatten ∧
    ∀ root : EuclideanSpace ℝ (Fin d),
      Finset.sum Finset.univ (fun i => ((lambda i : ℝ)*Real.exp
        (Finset.sum Finset.univ (fun j => (v i j : ℝ)*root j))) •
          WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0 →
      ‖WithLp.toLp 2 (fun j => (terminal j : ℝ))-root‖ ≤ 1/(4*(2 : ℝ)^p) := by
  obtain ⟨C,k,hC,hsize⟩ := traceSize
  refine ⟨C,k,hC,?_⟩
  intro N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv hlambdaBounds hlambda hzero hI hO hE
  let objectiveOracle := fun n q precision h weights shift => (O n q precision h weights shift).1
  let probabilityOracle := fun n q precision h weights shift z => (E n q precision h weights shift z).2.2.1
  let Step := Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
  let stage := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E
  let initial : Finset (Fin N) × (Fin d → ℚ) := (∅,0)
  obtain ⟨T₀,states₀,queries₀,terminal₀,transactions₀,hcall₀,hrest₀⟩ :=
    chosen N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv
      hlambdaBounds hlambda hzero hI hO hE
  have hnot : LemmaChosenRecursion.loop stage (d+1) initial ≠ none := by
    intro hfail
    have hc : Conway.Shared.convexComputedRecursionData N d S p v lambda I O E (d+1) (∅,0) = none := by
      rw [← LemmaChosenRecursion.concrete_loop N d S p v lambda I O E]
      exact hfail
    rw [hcall₀] at hc
    contradiction
  have hstage := stages N d S p v lambda I O E hS hNpos hN hd hlambda hzero hI hO hE
  have hs (state : Finset (Fin N) × (Fin d → ℚ)) :
      Step state (stage state).2.1 (stage state).1 := (hstage state).1
  have hcount (state : Finset (Fin N) × (Fin d → ℚ)) :
      (stage state).2.2.length ≤ 3*N+2*d+6 := (hstage state).2.1
  obtain ⟨T,states,queries,terminal,transactions,hcall,hT,hstart,hsteps,hterminal,hqueries,htx,htxEq⟩ :=
    LemmaChosenRecursion.successful_execution stage (3*N+2*d+6) hcount (d+1) initial hnot
  have hcontinued (i : Fin T) :
      Step (states i.castSucc) (queries i.castSucc) (Sum.inl (states i.succ)) := by
    have hh := hs (states i.castSucc)
    rw [hsteps i,hqueries i.castSucc] at hh
    exact hh
  have hlast : Step (states (Fin.last T)) (queries (Fin.last T)) (Sum.inr terminal) := by
    have hh := hs (states (Fin.last T))
    rw [hterminal,hqueries (Fin.last T)] at hh
    exact hh
  have hfull := hsize N d S Q p a v lambda objectiveOracle probabilityOracle
    hS hNpos hN hd hQ hQb ha hv hlambda hlambdaBounds hzero hO hE
  dsimp only at hfull
  have hb := hfull.2 T states (fun i => queries i.castSucc) (queries (Fin.last T)) terminal
    hstart hcontinued hlast
  obtain ⟨hTd,hstates,hcontWords,htermLength,htermWords,hfinal,herror⟩ := hb
  have hwords (i : Fin (T+1)) : ∀ word ∈ queries i, word.length ≤ C*(S+p+2)^k := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact htermWords
    · exact (hcontWords j).2
  refine ⟨T,states,queries,terminal,transactions,?_,hTd,?_,hstates,hfinal,htxEq,herror⟩
  · rw [← LemmaChosenRecursion.concrete_loop N d S p v lambda I O E]
    exact hcall
  · intro i word hw
    apply hwords i word
    rw [← hqueries i]
    exact hw

#print axioms actual_chosen_trace_bounds

end LemmaChosenTraceSize

namespace LemmaChosenBackendBounds

lemma flattened_cost_bound {α : Type} (cost : α → ℕ) (bound : ℕ) (n : ℕ) :
    ∀ xs : Fin n → List α, (∀ i, ((xs i).map cost).sum ≤ bound) →
      (((List.ofFn xs).flatten).map cost).sum ≤ n*bound := by
  induction n with
  | zero => intro xs h; simp
  | succ n ih =>
    intro xs h
    rw [List.ofFn_succ,List.flatten_cons,List.map_append,List.sum_append]
    calc
      _ ≤ bound+n*bound := Nat.add_le_add (h 0) (ih (fun i => xs i.succ) (fun i => h i.succ))
      _ = (n+1)*bound := by ring

lemma actual_chosen_backend_bounds
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (charts : Conway.Targets.convexComputedNormalChartAndCalls)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount)
    (traceSize : Conway.Targets.convexRecursiveTraceAccuracyAndSize)
    (chosen : Conway.Targets.convexComputedRecursionTerminationAndTrace)
    (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
    (pi : LemmaPrimaryCalls.Program Ri) (po : LemmaPrimaryCalls.Program Ro)
    (pe : LemmaPrimaryCalls.Program Re) :
  ∃ Ct kt : ℕ, 0 < Ct ∧
  ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ →
      Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (O : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ)
    (E : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
      ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ),
  2 ≤ S → 0 < N → N ≤ S → d ≤ S →
  0 < Q → Q ≤ 2^S →
  (∀ i j, (a i j).natAbs ≤ 2^(3*S)) →
  (∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) →
  (∀ i, (lambda i).num.natAbs ≤ 2^S ∧ (lambda i).den ≤ 2^S) →
  (∀ i, 0 < lambda i) →
  (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
    (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
  (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
    ((I m A).1 = true ↔ A.det ≠ 0) ∧
      (I m A).2.1 = A⁻¹) →
  (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
      (Set.range (fun i j => (h i j : ℝ)))) →
    ∀ z : Fin q → ℝ,
      Conway.Shared.convexShiftedObjective n q h weights shift
        (fun j => ((O n q precision h weights shift).1 j : ℝ)) ≤
      Conway.Shared.convexShiftedObjective n q h weights shift z + 1/(2 : ℝ)^precision) →
  (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
      (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    let terms : Fin n → ℝ := fun i => (weights i : ℝ)*Real.exp
      ((shift i : ℝ)+Finset.sum Finset.univ (fun j => (h i j : ℝ)*(z j : ℝ)))
    ∀ i, abs (((E n q precision h weights shift z).2.2.1 i : ℝ)-
      terms i/Finset.sum Finset.univ terms) ≤ 1/(2 : ℝ)^precision) →

  LemmaComputedChart.InverseSpec Ri Ci ki pi I →
  LemmaPrimaryCalls.ObjectiveRunSpec Ro Co ko po O →
  LemmaPrimaryCalls.EvaluationRunSpec Re Ce ke pe E →
  let L : ℕ := Ct*(S+p+2)^kt
  let A : ℕ := 10^6*(S+3)^4
  let P : ℕ := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
  let cap : ℕ := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
  ∃ (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
      (queries : Fin (T+1) → List (List Bool)) (terminal : Fin d → ℚ)
      (transactions : List (Fin 3 × (List Bool × List Bool × ℕ))),
    Conway.Shared.convexComputedRecursionData N d S p v lambda I O E (d+1) (∅,0) =
      some (terminal,List.ofFn states,List.ofFn queries,transactions) ∧
    T ≤ d ∧
    (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ L ∧
    (transactions.map (fun t => t.2.2.2)).sum ≤ (d+1)*(3*N+2*d+6)*cap ∧
    (transactions.map (fun t => t.2.2.1.length)).sum ≤ (d+1)*(3*N+2*d+6)*(A+L+cap) ∧
    (∀ t ∈ transactions,
      t.2.1.length ≤ A+L ∧ t.2.2.2 ≤ cap ∧ t.2.2.1.length ≤ A+L+cap) ∧
    (∀ t ∈ transactions,
      (t.1 = 0 → Conway.Shared.convexBitRuns Ri pi t.2.1 t.2.2.1 t.2.2.2) ∧
      (t.1 = 1 → Conway.Shared.convexBitRuns Ro po t.2.1 t.2.2.1 t.2.2.2) ∧
      (t.1 = 2 → Conway.Shared.convexBitRuns Re pe t.2.1 t.2.2.1 t.2.2.2)) ∧
    ∀ root : EuclideanSpace ℝ (Fin d),
      Finset.sum Finset.univ (fun i => ((lambda i : ℝ)*Real.exp
        (Finset.sum Finset.univ (fun j => (v i j : ℝ)*root j))) •
          WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0 →
      ‖WithLp.toLp 2 (fun j => (terminal j : ℝ))-root‖ ≤ 1/(4*(2 : ℝ)^p) := by
  obtain ⟨Ct,kt,hCt,hsize⟩ := LemmaChosenTraceSize.actual_chosen_trace_bounds traceSize chosen stages
  refine ⟨Ct,kt,hCt,?_⟩
  intro N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv hlambdaBounds hlambda hzero hI hO hE hIRun hORun hERun
  let L : ℕ := Ct*(S+p+2)^kt
  let A : ℕ := 10^6*(S+3)^4
  let P : ℕ := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
  let cap : ℕ := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
  let stage := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E
  obtain ⟨T,states,queries,terminal,transactions,hcall,hTd,hinputs,hstates,hfinal,htxEq,herror⟩ :=
    hsize N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv
      hlambdaBounds hlambda hzero hI hO hE
  have hper (i : Fin (T+1)) := LemmaAllBackendCalls.all_stage_backend_totals
    analytic bits basis auxiliary accuracy charts Ri Ci ki Ro Co ko Re Ce ke pi po pe
    N d S Q p L a v lambda I O E hIRun hORun hERun hS hN hd hQ hQb ha hv
    hlambda hzero (states i) (hinputs i)
  have htime (i : Fin (T+1)) : ((stage (states i)).2.2.map (fun t => t.2.2.2)).sum ≤
      (3*N+2*d+6)*cap := (hper i).2.1
  have hwidth (i : Fin (T+1)) : ((stage (states i)).2.2.map (fun t => t.2.2.1.length)).sum ≤
      (3*N+2*d+6)*(A+L+cap) := (hper i).2.2
  have member_stage (t : Fin 3 × (List Bool × List Bool × ℕ)) (ht : t ∈ transactions) :
      ∃ i : Fin (T+1), t ∈ (stage (states i)).2.2 := by
    rw [htxEq] at ht
    obtain ⟨xs,hxs,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hxs
    exact ⟨i,ht⟩
  refine ⟨T,states,queries,terminal,transactions,hcall,hTd,hfinal,?_,?_,?_,?_,herror⟩
  · rw [htxEq]
    have hh := flattened_cost_bound (fun t : Fin 3 × (List Bool × List Bool × ℕ) => t.2.2.2)
      ((3*N+2*d+6)*cap) (T+1) (fun i => (stage (states i)).2.2) htime
    exact hh.trans (by simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_right ((3*N+2*d+6)*cap) (Nat.add_le_add_right hTd 1))
  · rw [htxEq]
    have hh := flattened_cost_bound (fun t : Fin 3 × (List Bool × List Bool × ℕ) => t.2.2.1.length)
      ((3*N+2*d+6)*(A+L+cap)) (T+1) (fun i => (stage (states i)).2.2) hwidth
    exact hh.trans (by simpa only [Nat.mul_assoc] using
      Nat.mul_le_mul_right ((3*N+2*d+6)*(A+L+cap)) (Nat.add_le_add_right hTd 1))
  · intro t ht
    obtain ⟨i,hi⟩ := member_stage t ht
    exact (hper i).1 t hi
  · intro t ht
    obtain ⟨i,hi⟩ := member_stage t ht
    have hinverse := LemmaStageCalls.all_stage_inverse_calls analytic bits basis auxiliary
      Ri Ci ki pi I O E hIRun N d S Q p a v lambda (states i) hS hd hQ hQb ha hv
    have hprimary := LemmaPrimaryCalls.normalized_stage_primary_calls accuracy charts
      Ri Ci ki Ro Co ko Re Ce ke pi po pe N d S Q p L a v lambda I O E
      hIRun hORun hERun hS hN hd hQ hQb ha hv hlambda hzero (states i) (hinputs i)
    exact ⟨fun hz => (hinverse t hi hz).1,
      fun ho => ((hprimary t hi).1 ho).1,fun he => ((hprimary t hi).2 he).1⟩

#print axioms flattened_cost_bound
#print axioms actual_chosen_backend_bounds

end LemmaChosenBackendBounds


set_option maxHeartbeats 2000000
namespace LemmaBitComposition

abbrev Bank (R : ℕ) := Fin (R + 1) → List Bool
abbrev Configuration (R : ℕ) := (ℕ × Bank R) ⊕ List Bool
abbrev Program (R : ℕ) := List (Option ((Fin (R + 1) × Bool × ℕ) ⊕
  (Fin (R + 1) × ℕ × ℕ × ℕ)))

def transition {R : ℕ} (program : Program R) : Configuration R → Configuration R :=
  fun config => match config with
  | Sum.inr bits => Sum.inr bits
  | Sum.inl (pc, bank) =>
    match (program[pc]?).join with
    | none => Sum.inr (bank 0)
    | some (Sum.inl (i, bit, next)) =>
      Sum.inl (next, Function.update bank i (bit :: bank i))
    | some (Sum.inr (i, emptyTarget, zeroTarget, oneTarget)) =>
      match bank i with
      | [] => Sum.inl (emptyTarget, bank)
      | false :: rest => Sum.inl (zeroTarget, Function.update bank i rest)
      | true :: rest => Sum.inl (oneTarget, Function.update bank i rest)

def initial (R : ℕ) (input : List Bool) : Configuration R :=
  Sum.inl (0, fun i => if i = 0 then input else [])

lemma runs_unfold {R : ℕ} (program : Program R) (input output : List Bool) (n : ℕ) :
    Conway.Shared.convexBitRuns R program input output n ↔
      (transition program)^[n] (initial R input) = Sum.inr output := Iff.rfl

@[simp] lemma transition_halted {R : ℕ} (program : Program R) (output : List Bool) :
    transition program (Sum.inr output) = Sum.inr output := rfl

@[simp] lemma iterate_halted {R : ℕ} (program : Program R) (output : List Bool) (n : ℕ) :
    (transition program)^[n] (Sum.inr output) = Sum.inr output := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Function.iterate_succ_apply, transition_halted] using ih

lemma runs_mono {R : ℕ} {program : Program R} {input output : List Bool} {n m : ℕ}
    (run : Conway.Shared.convexBitRuns R program input output n) (hnm : n ≤ m) :
    Conway.Shared.convexBitRuns R program input output m := by
  rw [runs_unfold] at run ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [Nat.add_comm n k, Function.iterate_add_apply, run]
  exact iterate_halted program output k


end LemmaBitComposition


namespace LemmaClockDecoded

def outputAt (R : ℕ) (program : LemmaBitComposition.Program R)
    (input : List Bool) (clock : ℕ) : Option (List Bool) :=
  match (LemmaBitComposition.transition program)^[clock] (LemmaBitComposition.initial R input) with
  | Sum.inl _ => none
  | Sum.inr word => some word

def decodeAt {α : Type} (decode : List Bool → Option α)
    (R : ℕ) (program : LemmaBitComposition.Program R) (input : List Bool) (clock : ℕ) : Option α :=
  (outputAt R program input clock).bind decode

lemma outputAt_of_run (R : ℕ) (program : LemmaBitComposition.Program R)
    (input output : List Bool) (steps clock : ℕ)
    (hrun : Conway.Shared.convexBitRuns R program input output steps) (hle : steps ≤ clock) :
    outputAt R program input clock = some output := by
  have hp := LemmaBitComposition.runs_mono hrun hle
  change (LemmaBitComposition.transition program)^[clock] (LemmaBitComposition.initial R input) = Sum.inr output at hp
  simp only [outputAt,hp]

lemma decodeAt_of_run {α : Type} (decode : List Bool → Option α)
    (R : ℕ) (program : LemmaBitComposition.Program R)
    (input output : List Bool) (steps clock : ℕ) (answer : α)
    (hrun : Conway.Shared.convexBitRuns R program input output steps) (hle : steps ≤ clock)
    (hdecode : decode output = some answer) :
    decodeAt decode R program input clock = some answer := by
  unfold decodeAt
  rw [outputAt_of_run R program input output steps clock hrun hle,Option.bind_some,hdecode]

lemma inverse_packet_at_clock
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips)
    (R C k m : ℕ) (program : LemmaBitComposition.Program R)
    (A matrix : Matrix (Fin m) (Fin m) ℚ) (flag : Bool) (steps : ℕ)
    (hrun :
      let input := Conway.Shared.convexBinaryCodec [m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)));
      let output := Conway.Shared.convexBinaryCodec [if flag then 1 else 0,m] []
        ((List.finRange m).flatMap (fun i => (List.finRange m).map (matrix i)));
      Conway.Shared.convexBitRuns R program input output steps)
    (hle : steps ≤ C*((Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))).length+1)^k) :
    let input := Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
    decodeAt (Conway.Shared.convexBackendReplyDecoders.2.1 m) R program input
      (C*(input.length+1)^k) = some (flag,matrix) := by
  exact decodeAt_of_run _ R program _ _ steps _ (flag,matrix) hrun hle (roundTrips.2.1 m flag matrix)

lemma objective_packet_at_clock
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips)
    (R C k n q precision : ℕ) (program : LemmaBitComposition.Program R)
    (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ) (z : Fin q → ℚ) (steps : ℕ)
    (hrun :
      let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift);
      Conway.Shared.convexBitRuns R program input
        (Conway.Shared.convexBinaryCodec [q] [] (List.ofFn z)) steps)
    (hle : steps ≤ C*((Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)).length+precision+1)^k) :
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)
    decodeAt (Conway.Shared.convexBackendReplyDecoders.2.2.1 q) R program input
      (C*(input.length+precision+1)^k) = some z := by
  exact decodeAt_of_run _ R program _ _ steps _ z hrun hle (roundTrips.2.2.1 q z)

lemma evaluation_packet_at_clock
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips)
    (R C k n q precision : ℕ) (program : LemmaBitComposition.Program R)
    (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ) (z : Fin q → ℚ)
    (value : ℚ) (gradient : Fin q → ℚ) (probability : Fin n → ℚ) (steps : ℕ)
    (hrun :
      let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift ++ List.ofFn z);
      Conway.Shared.convexBitRuns R program input
        (Conway.Shared.convexBinaryCodec [q+1,n] []
          (value :: (List.ofFn gradient ++ List.ofFn probability))) steps)
    (hle : steps ≤ C*((Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)).length+precision+1)^k) :
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
    decodeAt (Conway.Shared.convexBackendReplyDecoders.2.2.2 n q) R program input
      (C*(input.length+precision+1)^k) = some (value,gradient,probability) := by
  exact decodeAt_of_run _ R program _ _ steps _ (value,gradient,probability) hrun hle
    (roundTrips.2.2.2 n q value gradient probability)

#print axioms outputAt_of_run
#print axioms inverse_packet_at_clock
#print axioms objective_packet_at_clock
#print axioms evaluation_packet_at_clock

end LemmaClockDecoded

open scoped BigOperators
set_option maxHeartbeats 3000000
namespace LemmaDecodedFamily

abbrev Program := LemmaBitComposition.Program
abbrev InvResponse := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
abbrev ObjResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
abbrev EvalResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
  ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ

-- Literal clauses of L16, retaining accuracy and run information together.
def InverseFullSpec (R C k : ℕ) (program : Program R) (I : InvResponse) : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ),
    let answer := I m A
    let input := Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
    let output := Conway.Shared.convexBinaryCodec [if answer.1 then 1 else 0,m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (answer.2.1 i)))
    (answer.1 = true ↔ A.det ≠ 0) ∧ answer.2.1 = A⁻¹ ∧
      Conway.Shared.convexBitRuns R program input output answer.2.2 ∧
      answer.2.2 ≤ C*(input.length+1)^k ∧
      output.length ≤ input.length+C*(input.length+1)^k

def ObjectiveFullSpec (R C k : ℕ) (program : Program R) (O : ObjResponse) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range (fun i j => (h i j : ℝ)))) →
    let answer := O n q precision h weights shift
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)
    let output := Conway.Shared.convexBinaryCodec [q] [] (List.ofFn answer.1)
    Conway.Shared.convexBitRuns R program input output answer.2 ∧
      answer.2 ≤ C*(input.length+precision+1)^k ∧
      output.length ≤ input.length+C*(input.length+precision+1)^k ∧
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift (fun j => (answer.1 j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z+1/(2 : ℝ)^precision

def EvaluationFullSpec (R C k : ℕ) (program : Program R) (E : EvalResponse) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    let answer := E n q precision h weights shift z
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
    let output := Conway.Shared.convexBinaryCodec [q+1,n] []
      (answer.1 :: (List.ofFn answer.2.1 ++ List.ofFn answer.2.2.1))
    let score : Fin n → ℝ := fun i => (shift i : ℝ)+∑ j, (h i j : ℝ)*(z j : ℝ)
    let mass : ℝ := ∑ i, (weights i : ℝ)*Real.exp (score i)
    Conway.Shared.convexBitRuns R program input output answer.2.2.2 ∧
      answer.2.2.2 ≤ C*(input.length+precision+1)^k ∧
      output.length ≤ input.length+C*(input.length+precision+1)^k ∧
      abs ((answer.1 : ℝ)-Real.log mass) ≤ 1/(2 : ℝ)^precision ∧
      (∀ j, abs ((answer.2.1 j : ℝ)-(∑ i, (weights i : ℝ)*Real.exp (score i)*(h i j : ℝ))/mass) ≤
        1/(2 : ℝ)^precision) ∧
      ∀ i, abs ((answer.2.2.1 i : ℝ)-(weights i : ℝ)*Real.exp (score i)/mass) ≤ 1/(2 : ℝ)^precision

def decodedInverse (R C k : ℕ) (program : Program R) : InvResponse := fun m A =>
  let input := Conway.Shared.convexBinaryCodec [m] []
    ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
  let clock := C*(input.length+1)^k
  let decoded := (LemmaClockDecoded.decodeAt (Conway.Shared.convexBackendReplyDecoders.2.1 m)
    R program input clock).getD (false,0)
  (decoded.1,decoded.2,clock)

def decodedObjective (R C k : ℕ) (program : Program R) : ObjResponse := fun n q precision h weights shift =>
  let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
    ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
      List.ofFn weights ++ List.ofFn shift)
  let clock := C*(input.length+precision+1)^k
  let decoded := (LemmaClockDecoded.decodeAt (Conway.Shared.convexBackendReplyDecoders.2.2.1 q)
    R program input clock).getD 0
  (decoded,clock)

def decodedEvaluation (R C k : ℕ) (program : Program R) : EvalResponse := fun n q precision h weights shift z =>
  let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
    ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
      List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
  let clock := C*(input.length+precision+1)^k
  let decoded := (LemmaClockDecoded.decodeAt (Conway.Shared.convexBackendReplyDecoders.2.2.2 n q)
    R program input clock).getD (0,0,0)
  (decoded.1,decoded.2.1,decoded.2.2,clock)

lemma selected_decoded_families
    (fixed : Conway.Targets.convexFixedBackendResponses)
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips) :
    (∃ (R C k : ℕ) (program : Program R), InverseFullSpec R C k program (decodedInverse R C k program)) ∧
    (∃ (R C k : ℕ) (program : Program R), ObjectiveFullSpec R C k program (decodedObjective R C k program)) ∧
    (∃ (R C k : ℕ) (program : Program R), EvaluationFullSpec R C k program (decodedEvaluation R C k program)) := by
  obtain ⟨Ri,Ci,ki,pi,I,hI⟩ := fixed.1
  obtain ⟨Ro,Co,ko,po,O,hO⟩ := fixed.2.1
  obtain ⟨Re,Ce,ke,pe,E,hE⟩ := fixed.2.2
  refine ⟨?_,?_,?_⟩
  · refine ⟨Ri,Ci,ki,pi,?_⟩
    intro m A
    let input := Conway.Shared.convexBinaryCodec [m] []
      ((List.finRange m).flatMap (fun i => (List.finRange m).map (A i)))
    have hi := hI m A
    have hp := LemmaClockDecoded.inverse_packet_at_clock roundTrips Ri Ci ki m pi A (I m A).2.1
      (I m A).1 (I m A).2.2 hi.2.2.1 hi.2.2.2.1
    have heq : decodedInverse Ri Ci ki pi m A =
        ((I m A).1,(I m A).2.1,Ci*(input.length+1)^ki) := by
      simp only [decodedInverse,hp,Option.getD_some,input]
    dsimp only
    rw [heq]
    exact ⟨hi.1,hi.2.1,LemmaBitComposition.runs_mono hi.2.2.1 hi.2.2.2.1,le_rfl,hi.2.2.2.2⟩
  · refine ⟨Ro,Co,ko,po,?_⟩
    intro n q precision h weights shift hn hw hz
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift)
    have ho := hO n q precision h weights shift hn hw hz
    have hp := LemmaClockDecoded.objective_packet_at_clock roundTrips Ro Co ko n q precision po
      h weights shift (O n q precision h weights shift).1 (O n q precision h weights shift).2 ho.1 ho.2.1
    have heq : decodedObjective Ro Co ko po n q precision h weights shift =
        ((O n q precision h weights shift).1,Co*(input.length+precision+1)^ko) := by
      simp only [decodedObjective,hp,Option.getD_some,input]
    dsimp only
    rw [heq]
    exact ⟨LemmaBitComposition.runs_mono ho.1 ho.2.1,le_rfl,ho.2.2.1,ho.2.2.2⟩
  · refine ⟨Re,Ce,ke,pe,?_⟩
    intro n q precision h weights shift z hn hw
    let input := Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ List.ofFn z)
    have he := hE n q precision h weights shift z hn hw
    have hp := LemmaClockDecoded.evaluation_packet_at_clock roundTrips Re Ce ke n q precision pe
      h weights shift z (E n q precision h weights shift z).1 (E n q precision h weights shift z).2.1
      (E n q precision h weights shift z).2.2.1 (E n q precision h weights shift z).2.2.2 he.1 he.2.1
    have heq : decodedEvaluation Re Ce ke pe n q precision h weights shift z =
        ((E n q precision h weights shift z).1,(E n q precision h weights shift z).2.1,
          (E n q precision h weights shift z).2.2.1,Ce*(input.length+precision+1)^ke) := by
      simp only [decodedEvaluation,hp,Option.getD_some,input]
    dsimp only
    rw [heq]
    exact ⟨LemmaBitComposition.runs_mono he.1 he.2.1,le_rfl,he.2.2.1,he.2.2.2⟩

#print axioms selected_decoded_families

end LemmaDecodedFamily

namespace LemmaDecodedSolver

lemma actual_decoded_backend_solver
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (charts : Conway.Targets.convexComputedNormalChartAndCalls)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount)
    (traceSize : Conway.Targets.convexRecursiveTraceAccuracyAndSize)
    (chosen : Conway.Targets.convexComputedRecursionTerminationAndTrace)
    (fixed : Conway.Targets.convexFixedBackendResponses)
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips) :
  ∃ (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
      (pi : LemmaDecodedFamily.Program Ri) (po : LemmaDecodedFamily.Program Ro)
      (pe : LemmaDecodedFamily.Program Re),
    let I := LemmaDecodedFamily.decodedInverse Ri Ci ki pi
    let O := LemmaDecodedFamily.decodedObjective Ro Co ko po
    let E := LemmaDecodedFamily.decodedEvaluation Re Ce ke pe
    ∃ Ct kt : ℕ, 0 < Ct ∧
    ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ),
  2 ≤ S → 0 < N → N ≤ S → d ≤ S →
  0 < Q → Q ≤ 2^S →
  (∀ i j, (a i j).natAbs ≤ 2^(3*S)) →
  (∀ i j, v i j = (a i j : ℚ)/(Q : ℚ)) →
  (∀ i, (lambda i).num.natAbs ≤ 2^S ∧ (lambda i).den ≤ 2^S) →
  (∀ i, 0 < lambda i) →
  (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
    (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →

      let L : ℕ := Ct*(S+p+2)^kt
  let A : ℕ := 10^6*(S+3)^4
  let P : ℕ := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
  let cap : ℕ := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
  ∃ (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
      (queries : Fin (T+1) → List (List Bool)) (terminal : Fin d → ℚ)
      (transactions : List (Fin 3 × (List Bool × List Bool × ℕ))),
    Conway.Shared.convexComputedRecursionData N d S p v lambda I O E (d+1) (∅,0) =
      some (terminal,List.ofFn states,List.ofFn queries,transactions) ∧
    T ≤ d ∧
    (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ L ∧
    (transactions.map (fun t => t.2.2.2)).sum ≤ (d+1)*(3*N+2*d+6)*cap ∧
    (transactions.map (fun t => t.2.2.1.length)).sum ≤ (d+1)*(3*N+2*d+6)*(A+L+cap) ∧
    (∀ t ∈ transactions,
      t.2.1.length ≤ A+L ∧ t.2.2.2 ≤ cap ∧ t.2.2.1.length ≤ A+L+cap) ∧
    (∀ t ∈ transactions,
      (t.1 = 0 → Conway.Shared.convexBitRuns Ri pi t.2.1 t.2.2.1 t.2.2.2) ∧
      (t.1 = 1 → Conway.Shared.convexBitRuns Ro po t.2.1 t.2.2.1 t.2.2.2) ∧
      (t.1 = 2 → Conway.Shared.convexBitRuns Re pe t.2.1 t.2.2.1 t.2.2.2)) ∧
    ∀ root : EuclideanSpace ℝ (Fin d),
      Finset.sum Finset.univ (fun i => ((lambda i : ℝ)*Real.exp
        (Finset.sum Finset.univ (fun j => (v i j : ℝ)*root j))) •
          WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0 →
      ‖WithLp.toLp 2 (fun j => (terminal j : ℝ))-root‖ ≤ 1/(4*(2 : ℝ)^p) := by
  obtain ⟨⟨Ri,Ci,ki,pi,si⟩,⟨Ro,Co,ko,po,so⟩,⟨Re,Ce,ke,pe,se⟩⟩ :=
    LemmaDecodedFamily.selected_decoded_families fixed roundTrips
  refine ⟨Ri,Ci,ki,Ro,Co,ko,Re,Ce,ke,pi,po,pe,?_⟩
  dsimp only
  obtain ⟨Ct,kt,hCt,hall⟩ := LemmaChosenBackendBounds.actual_chosen_backend_bounds
    analytic bits basis auxiliary accuracy charts stages traceSize chosen Ri Ci ki Ro Co ko Re Ce ke pi po pe
  refine ⟨Ct,kt,hCt,?_⟩
  intro N d S Q p a v lambda hS hNpos hN hd hQ hQb ha hv hlambdaBounds hlambda hzero
  let I := LemmaDecodedFamily.decodedInverse Ri Ci ki pi
  let O := LemmaDecodedFamily.decodedObjective Ro Co ko po
  let E := LemmaDecodedFamily.decodedEvaluation Re Ce ke pe
  apply hall N d S Q p a v lambda I O E hS hNpos hN hd hQ hQb ha hv hlambdaBounds hlambda hzero
  · intro m A
    exact ⟨(si m A).1,(si m A).2.1⟩
  · intro n q precision h weights shift hn hw hz
    exact (so n q precision h weights shift hn hw hz).2.2.2
  · intro n q precision h weights shift z hn hw
    exact (se n q precision h weights shift z hn hw).2.2.2.2.2
  · intro m A
    have hh := si m A
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
  · intro n q precision h weights shift hn hw hz
    have hh := so n q precision h weights shift hn hw hz
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · intro n q precision h weights shift z hn hw
    have hh := se n q precision h weights shift z hn hw
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

#print axioms actual_decoded_backend_solver

end LemmaDecodedSolver

set_option maxHeartbeats 3000000
namespace LemmaOriginalDecode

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


abbrev Input := Σ N d : ℕ, ℕ × (Fin N → Fin d → ℚ) × (Fin d → ℚ) × (Fin N → ℚ)

def payload (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) : List ℚ :=
  (List.finRange N).flatMap (fun i => (List.finRange d).map (C i)) ++ List.ofFn b ++ List.ofFn lambda

def decodeOriginal (word : List Bool) : Option Input := do
  let (header,integers,rs) ← Conway.Shared.convexBackendReplyDecoders.1 word
  match header with
  | [N,d,p] =>
    if integers = [] ∧ N ≤ rs.length ∧ d ≤ rs.length ∧ rs.length = N*d+d+N then
      some ⟨N,d,p,(fun i j => rs.getD (i.val*d+j.val) 0),
        (fun j => rs.getD (N*d+j.val) 0),(fun i => rs.getD (N*d+d+i.val) 0)⟩
    else none
  | _ => none

lemma payload_length (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) :
    (payload N d C b lambda).length = N*d+d+N := by
  simp only [payload,List.length_append,List.length_ofFn,legacy_rows,flatRows_length]

lemma payload_matrix (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ)
    (i : Fin N) (j : Fin d) : (payload N d C b lambda).getD (i.val*d+j.val) 0 = C i j := by
  let rows := (List.finRange N).flatMap (fun i => (List.finRange d).map (C i))
  have hl : rows.length = N*d := by simpa only [rows,flatRows_length] using congrArg List.length (legacy_rows N d C)
  have hidx : i.val*d+j.val < rows.length := by
    rw [hl]
    calc
      _ < (i.val+1)*d := by nlinarith [j.isLt]
      _ ≤ N*d := Nat.mul_le_mul_right d (by omega)
  change ((rows ++ List.ofFn b) ++ List.ofFn lambda).getD _ 0 = _
  rw [List.append_assoc,List.getD_append rows _ 0 _ hidx]
  exact (congrArg (fun xs : List ℚ => xs.getD (i.val*d+j.val) 0) (legacy_rows N d C)).trans
    (flatRows_get N d C i j)

lemma payload_target (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ)
    (j : Fin d) : (payload N d C b lambda).getD (N*d+j.val) 0 = b j := by
  let rows := (List.finRange N).flatMap (fun i => (List.finRange d).map (C i))
  have hl : rows.length = N*d := by simpa only [rows,flatRows_length] using congrArg List.length (legacy_rows N d C)
  change ((rows ++ List.ofFn b) ++ List.ofFn lambda).getD _ 0 = _
  rw [List.append_assoc,List.getD_append_right rows _ 0 _ (by omega),hl]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getD_append (List.ofFn b) _ 0 j.val (by simpa using j.isLt)]
  exact ofFn_getD d b j

lemma payload_prior (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ)
    (i : Fin N) : (payload N d C b lambda).getD (N*d+d+i.val) 0 = lambda i := by
  let rows := (List.finRange N).flatMap (fun i => (List.finRange d).map (C i))
  have hl : rows.length = N*d := by simpa only [rows,flatRows_length] using congrArg List.length (legacy_rows N d C)
  change ((rows ++ List.ofFn b) ++ List.ofFn lambda).getD _ 0 = _
  rw [List.getD_append_right (rows ++ List.ofFn b) _ 0 _ (by simp only [List.length_append,List.length_ofFn,hl]; omega)]
  simp only [List.length_append,List.length_ofFn,hl,Nat.add_sub_cancel_left]
  exact ofFn_getD N lambda i

lemma original_roundtrip (roundTrips : Conway.Targets.convexBackendReplyRoundTrips)
    (N d p : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) :
    decodeOriginal (Conway.Shared.convexBinaryCodec [N,d,p] [] (payload N d C b lambda)) =
      some ⟨N,d,p,C,b,lambda⟩ := by
  have hl := payload_length N d C b lambda
  have hc : (fun i j => (payload N d C b lambda).getD (i.val*d+j.val) 0) = C := by
    funext i j
    exact payload_matrix N d C b lambda i j
  have hb : (fun j => (payload N d C b lambda).getD (N*d+j.val) 0) = b := by
    funext j
    exact payload_target N d C b lambda j
  have hp : (fun i => (payload N d C b lambda).getD (N*d+d+i.val) 0) = lambda := by
    funext i
    exact payload_prior N d C b lambda i
  have hn : N ≤ (payload N d C b lambda).length := by rw [hl]; omega
  have hd : d ≤ (payload N d C b lambda).length := by rw [hl]; omega
  have hguard : ([] : List ℤ) = [] ∧ N ≤ (payload N d C b lambda).length ∧
      d ≤ (payload N d C b lambda).length ∧ (payload N d C b lambda).length = N*d+d+N :=
    ⟨rfl,hn,hd,hl⟩
  unfold decodeOriginal
  rw [roundTrips.1]
  dsimp only [Bind.bind,Option.bind]
  rw [if_pos hguard]
  rw [hc,hb,hp]

lemma original_data_word_le_raw (N d p : ℕ) (rs : List ℚ) :
    (Conway.Shared.convexBinaryCodec [N,d] [] rs).length ≤
      (Conway.Shared.convexBinaryCodec [N,d,p] [] rs).length := by
  have h2 : (Nat.bits 2).length = 2 := by decide
  have h3 : (Nat.bits 3).length = 2 := by decide
  simp only [Conway.Shared.convexBinaryCodec,List.length_append,List.length_flatMap,
    List.flatMap_cons,List.flatMap_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
    List.map_cons,List.map_nil,List.length_replicate,h2,h3]
  omega

#print axioms original_roundtrip
#print axioms original_data_word_le_raw

end LemmaOriginalDecode


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaOriginalPacket
def encNat (n : ℕ) : List Bool :=
  List.replicate (Nat.bits n).length true ++ false :: Nat.bits n
def encInt (n : ℤ) : List Bool := decide (n < 0) :: encNat n.natAbs
def encRat (r : ℚ) : List Bool := encInt r.num ++ encNat r.den

lemma encNat_length (n : ℕ) : (encNat n).length = 2 * n.bits.length + 1 := by
  simp [encNat]; omega


def commonDen : List ℚ → ℕ
  | [] => 1
  | r :: rs => r.den * commonDen rs

lemma commonDenPositive (rs : List ℚ) : 0 < commonDen rs := by
  induction rs with
  | nil => simp [commonDen]
  | cons r rs ih => exact Nat.mul_pos r.den_pos ih

lemma commonDenDivides (rs : List ℚ) (r : ℚ) (hr : r ∈ rs) : r.den ∣ commonDen rs := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with h | h
    · subst r; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

lemma ratEncodingHeight (r : ℚ) :
    r.num.natAbs ≤ 2 ^ (encRat r).length ∧ r.den ≤ 2 ^ (encRat r).length := by
  have hn : r.num.natAbs.size ≤ (encRat r).length := by
    simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length,
      Nat.size_eq_bits_len]
    omega
  have hd : r.den.size ≤ (encRat r).length := by
    simp only [encRat, encInt, List.length_append, List.length_cons, encNat_length,
      Nat.size_eq_bits_len]
    omega
  exact ⟨(Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hn),
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) hd)⟩

lemma commonDenBound (rs : List ℚ) : commonDen rs ≤ 2 ^ (rs.flatMap encRat).length := by
  induction rs with
  | nil => simp [commonDen]
  | cons r rs ih =>
    simp only [commonDen, List.flatMap_cons, List.length_append, pow_add]
    exact Nat.mul_le_mul (ratEncodingHeight r).2 ih

lemma memberEncodingBound (r : ℚ) (rs : List ℚ) (hr : r ∈ rs) :
    (encRat r).length ≤ (rs.flatMap encRat).length := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hr with h | h
    · subst r; omega
    · exact (ih h).trans (Nat.le_add_left _ _)



def scaledNumerator (D : ℕ) (r : ℚ) : ℤ := r.num * (D/r.den : ℕ)

lemma scaled_representation (D : ℕ) (r : ℚ) (hD : 0 < D) (hdiv : r.den ∣ D) :
    r = (scaledNumerator D r : ℚ)/(D : ℚ) := by
  have hr : r*(r.den : ℚ) = (r.num : ℚ) := by
    exact ((div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp (Rat.num_div_den r)).symm
  have hd : (D : ℚ) = ((D/r.den : ℕ) : ℚ)*(r.den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hdiv).symm
  apply (eq_div_iff (by exact_mod_cast (ne_of_gt hD))).mpr
  calc
    _ = (r*(r.den : ℚ))*((D/r.den : ℕ) : ℚ) := by rw [hd]; ring
    _ = (r.num : ℚ)*((D/r.den : ℕ) : ℚ) := by rw [hr]
    _ = _ := by simp only [scaledNumerator,Int.cast_mul,Int.cast_natCast]

lemma literal_source_bounds (header : List ℕ) (integers : List ℤ) (rs : List ℚ) :
    let L := (Conway.Shared.convexBinaryCodec header integers rs).length
    0 < commonDen rs ∧ commonDen rs ≤ 2^L ∧
      (∀ r ∈ rs, r.num.natAbs ≤ 2^L ∧ r.den ≤ 2^L ∧
        (scaledNumerator (commonDen rs) r).natAbs ≤ 2^(2*L) ∧
        r = (scaledNumerator (commonDen rs) r : ℚ)/(commonDen rs : ℚ)) := by
  let L := (Conway.Shared.convexBinaryCodec header integers rs).length
  have hlen : (rs.flatMap encRat).length ≤ L := by
    change (rs.flatMap encRat).length ≤
      (encNat header.length ++ header.flatMap encNat ++ encNat integers.length ++
        integers.flatMap encInt ++ encNat rs.length ++ rs.flatMap encRat).length
    simp only [List.length_append]
    omega
  have hDb : commonDen rs ≤ 2^L := (commonDenBound rs).trans
    (Nat.pow_le_pow_right (by omega) hlen)
  refine ⟨commonDenPositive rs,hDb,?_⟩
  intro r hr
  have hh := ratEncodingHeight r
  have hm := (memberEncodingBound r rs hr).trans hlen
  have hn := hh.1.trans (Nat.pow_le_pow_right (by omega) hm)
  have hd := hh.2.trans (Nat.pow_le_pow_right (by omega) hm)
  refine ⟨hn,hd,?_,scaled_representation _ r (commonDenPositive rs) (commonDenDivides rs r hr)⟩
  calc
    _ = r.num.natAbs*(commonDen rs/r.den) := by
      simp only [scaledNumerator,Int.natAbs_mul,Int.natAbs_natCast]
    _ ≤ 2^L*2^L := Nat.mul_le_mul hn ((Nat.div_le_self _ _).trans hDb)
    _ = _ := by rw [← pow_add]; congr 1; omega

def originalPayload (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) : List ℚ :=
  (List.finRange N).flatMap (fun i => (List.finRange d).map (C i)) ++ List.ofFn b ++ List.ofFn lambda

lemma actual_packet_normalization
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) :
    let rs := originalPayload N d C b lambda
    let L := (Conway.Shared.convexBinaryCodec [N,d] [] rs).length
    let S := max 2 (2*L)
    let Q := commonDen rs
    let a : Fin N → Fin d → ℤ := fun i j => scaledNumerator Q (C i j)-scaledNumerator Q (b j)
    2 ≤ S ∧ N ≤ S ∧ d ≤ S ∧ S ≤ 2*L+2 ∧
      0 < Q ∧ Q ≤ 2^S ∧
      (∀ i j, (a i j).natAbs ≤ 2^(3*S)) ∧
      (∀ i j, C i j-b j = (a i j : ℚ)/(Q : ℚ)) ∧
      (∀ i, (lambda i).num.natAbs ≤ 2^S ∧ (lambda i).den ≤ 2^S) := by
  classical
  let rs := originalPayload N d C b lambda
  let L := (Conway.Shared.convexBinaryCodec [N,d] [] rs).length
  let S := max 2 (2*L)
  let Q := commonDen rs
  have hS : 2 ≤ S := Nat.le_max_left _ _
  have hSL : 2*L ≤ S := Nat.le_max_right _ _
  have hL : L ≤ S := by omega
  have hlarge : S ≤ 2*L+2 := by dsimp only [S]; omega
  have hcount : rs.length ≤ L := analytic.2.2.1 [N,d] [] rs
  have hN : N ≤ L := by
    have hh : N ≤ rs.length := by simp [rs,originalPayload]; omega
    exact hh.trans hcount
  have hd : d ≤ L := by
    have hh : d ≤ rs.length := by simp [rs,originalPayload]; omega
    exact hh.trans hcount
  have hCm (i : Fin N) (j : Fin d) : C i j ∈ rs := by
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
  have hbm (j : Fin d) : b j ∈ rs := by
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨j,rfl⟩
  have hlm (i : Fin N) : lambda i ∈ rs := by
    apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hh := literal_source_bounds [N,d] [] rs
  have hpow : 2^L ≤ 2^S := Nat.pow_le_pow_right (by omega) hL
  refine ⟨hS,hN.trans hL,hd.trans hL,hlarge,hh.1,hh.2.1.trans hpow,?_,?_,?_⟩
  · intro i j
    change (scaledNumerator Q (C i j)-scaledNumerator Q (b j)).natAbs ≤ 2^(3*S)
    calc
      _ ≤ (scaledNumerator Q (C i j)).natAbs+(scaledNumerator Q (b j)).natAbs :=
        Int.natAbs_sub_le _ _
      _ ≤ 2^(2*L)+2^(2*L) := Nat.add_le_add (hh.2.2 _ (hCm i j)).2.2.1
        (hh.2.2 _ (hbm j)).2.2.1
      _ = 2^(2*L+1) := by rw [pow_add]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · intro i j
    have hc := (hh.2.2 _ (hCm i j)).2.2.2
    have hb := (hh.2.2 _ (hbm j)).2.2.2
    change C i j-b j = ((scaledNumerator Q (C i j)-scaledNumerator Q (b j) : ℤ) : ℚ)/(Q : ℚ)
    rw [Int.cast_sub,sub_div,← hc,← hb]
  · intro i
    exact ⟨(hh.2.2 _ (hlm i)).1.trans hpow,(hh.2.2 _ (hlm i)).2.1.trans hpow⟩

#print axioms scaled_representation
#print axioms literal_source_bounds
#print axioms actual_packet_normalization

lemma translated_interior (N d : ℕ) (C : Fin N → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (hb : b ∈ interior (convexHull ℝ (Set.range C))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range (fun i => C i-b))) := by
  classical
  let e : EuclideanSpace ℝ (Fin d) ≃ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousAffineEquiv.vaddConst ℝ (-b)
  have hh : e '' convexHull ℝ (Set.range C) = convexHull ℝ (Set.range (fun i => C i-b)) := by
    change e.toAffineEquiv.toAffineMap '' convexHull ℝ (Set.range C) = _
    rw [AffineMap.image_convexHull]
    congr 1
    ext z
    constructor
    · rintro ⟨x,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨C i,⟨i,rfl⟩,rfl⟩
  have hm : e b ∈ interior (e '' convexHull ℝ (Set.range C)) := by
    change e.toHomeomorph b ∈ interior (e.toHomeomorph '' convexHull ℝ (Set.range C))
    rw [← e.toHomeomorph.image_interior]
    exact ⟨b,hb,rfl⟩
  have he : e b = 0 := by change b+(-b) = 0; simp
  rw [he,hh] at hm
  exact hm

lemma translated_weighted_moment (N d : ℕ) (C : Fin N → Fin d → ℝ)
    (b : Fin d → ℝ) (lambda : Fin N → ℝ) (u : Fin d → ℝ) :
    (∀ k, ∑ i, (C i k-b k)*lambda i*Real.exp (∑ l, C i l*u l) = 0) ↔
    (∀ k, ∑ i, (C i k-b k)*lambda i*Real.exp (∑ l, (C i l-b l)*u l) = 0) := by
  let factor := Real.exp (-(∑ l, b l*u l))
  have hf : factor ≠ 0 := Real.exp_ne_zero _
  have ht (i : Fin N) : Real.exp (∑ l, (C i l-b l)*u l) =
      Real.exp (∑ l, C i l*u l)*factor := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib,sub_eq_add_neg,Real.exp_add]
  have hh (k : Fin d) : (∑ i, (C i k-b k)*lambda i*Real.exp (∑ l, (C i l-b l)*u l)) =
      (∑ i, (C i k-b k)*lambda i*Real.exp (∑ l, C i l*u l))*factor := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [ht]
    ring
  simp only [hh,mul_eq_zero,hf,or_false]

#print axioms translated_interior
#print axioms translated_weighted_moment

lemma original_packet_interior (N d : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ)
    (hb : WithLp.toLp 2 (fun k => (b k : ℝ)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (C i k : ℝ)))))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => ((C i k-b k : ℚ) : ℝ))))) := by
  have hh := translated_interior N d (fun i => WithLp.toLp 2 (fun k => (C i k : ℝ)))
    (WithLp.toLp 2 (fun k => (b k : ℝ))) hb
  have heq : (fun i => WithLp.toLp 2 (fun k => ((C i k-b k : ℚ) : ℝ))) =
      (fun i => WithLp.toLp 2 (fun k => (C i k : ℝ)) - WithLp.toLp 2 (fun k => (b k : ℝ))) := by
    funext i
    ext k
    change ((C i k-b k : ℚ) : ℝ) = (C i k : ℝ)-(b k : ℝ)
    push_cast
    rfl
  rw [heq]
  exact hh

lemma normalized_log_moment (N d : ℕ) (C : Fin N → Fin d → ℝ)
    (b : Fin d → ℝ) (lambda : Fin N → ℝ) (u : Fin d → ℝ)
    (hlambda : ∀ i, 0 < lambda i) :
    Conway.Shared.convexZeroMoment N d (fun i k => C i k-b k)
      (fun i => Real.log (lambda i)) u ↔
      (∀ k, ∑ i, (C i k-b k)*lambda i*Real.exp (∑ l, C i l*u l) = 0) := by
  have hexp (i : Fin N) : Real.exp (Real.log (lambda i)+∑ l, (C i l-b l)*u l) =
      lambda i*Real.exp (∑ l, (C i l-b l)*u l) := by
    rw [Real.exp_add,Real.exp_log (hlambda i)]
  change (∀ k, ∑ i, (C i k-b k)*Real.exp (Real.log (lambda i)+∑ l, (C i l-b l)*u l) = 0) ↔ _
  simp_rw [hexp,← mul_assoc]
  exact (translated_weighted_moment N d C b lambda u).symm

#print axioms original_packet_interior
#print axioms normalized_log_moment

end LemmaOriginalPacket

namespace LemmaRawSolver

abbrev Transcript := List (Fin 3 × (List Bool × List Bool × ℕ))

def solveRaw (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
    (pi : LemmaDecodedFamily.Program Ri) (po : LemmaDecodedFamily.Program Ro)
    (pe : LemmaDecodedFamily.Program Re) (word : List Bool) : Option (List Bool × Transcript) :=
  (LemmaOriginalDecode.decodeOriginal word).bind (fun packet =>
    let N := packet.1
    let d := packet.2.1
    let p := packet.2.2.1
    let C := packet.2.2.2.1
    let b := packet.2.2.2.2.1
    let lambda := packet.2.2.2.2.2
    let dataLength := (Conway.Shared.convexBinaryCodec [N,d] [] (LemmaOriginalDecode.payload N d C b lambda)).length
    let S := max 2 (2*dataLength)
    let v := fun i j => C i j-b j
    (Conway.Shared.convexComputedRecursionData N d S p v lambda
      (LemmaDecodedFamily.decodedInverse Ri Ci ki pi)
      (LemmaDecodedFamily.decodedObjective Ro Co ko po)
      (LemmaDecodedFamily.decodedEvaluation Re Ce ke pe) (d+1) (∅,0)).map
        (fun result => (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn result.1),result.2.2.2)))

lemma raw_solver_on_packet
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips)
    (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
    (pi : LemmaDecodedFamily.Program Ri) (po : LemmaDecodedFamily.Program Ro)
    (pe : LemmaDecodedFamily.Program Re)
    (N d p : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) :
    let dataLength := (Conway.Shared.convexBinaryCodec [N,d] [] (LemmaOriginalDecode.payload N d C b lambda)).length
    let S := max 2 (2*dataLength)
    solveRaw Ri Ci ki Ro Co ko Re Ce ke pi po pe
      (Conway.Shared.convexBinaryCodec [N,d,p] [] (LemmaOriginalDecode.payload N d C b lambda)) =
      (Conway.Shared.convexComputedRecursionData N d S p (fun i j => C i j-b j) lambda
        (LemmaDecodedFamily.decodedInverse Ri Ci ki pi)
        (LemmaDecodedFamily.decodedObjective Ro Co ko po)
        (LemmaDecodedFamily.decodedEvaluation Re Ce ke pe) (d+1) (∅,0)).map
          (fun result => (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn result.1),result.2.2.2)) := by
  unfold solveRaw
  rw [LemmaOriginalDecode.original_roundtrip roundTrips]
  rfl

lemma raw_normalization_size
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d p : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ) :
    let rs := LemmaOriginalDecode.payload N d C b lambda
    let raw := Conway.Shared.convexBinaryCodec [N,d,p] [] rs
    let S := max 2 (2*(Conway.Shared.convexBinaryCodec [N,d] [] rs).length)
    S ≤ 2*raw.length+2 := by
  have hn := LemmaOriginalPacket.actual_packet_normalization analytic N d C b lambda
  have hb := hn.2.2.2.1
  have hl := LemmaOriginalDecode.original_data_word_le_raw N d p (LemmaOriginalDecode.payload N d C b lambda)
  exact hb.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 2)

#print axioms raw_solver_on_packet
#print axioms raw_normalization_size

end LemmaRawSolver

namespace LemmaOriginalCorollary

lemma original_packet_accuracy_and_backends
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (charts : Conway.Targets.convexComputedNormalChartAndCalls)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount)
    (traceSize : Conway.Targets.convexRecursiveTraceAccuracyAndSize)
    (chosen : Conway.Targets.convexComputedRecursionTerminationAndTrace)
    (fixed : Conway.Targets.convexFixedBackendResponses)
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips) :
  ∃ (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
      (pi : LemmaDecodedFamily.Program Ri) (po : LemmaDecodedFamily.Program Ro)
      (pe : LemmaDecodedFamily.Program Re) (Ct kt : ℕ), 0 < Ct ∧
  ∀ (N d p : ℕ) (C : Fin N → Fin d → ℚ) (b : Fin d → ℚ) (lambda : Fin N → ℚ),
    0 < N → (∀ i, 0 < lambda i) →
    WithLp.toLp 2 (fun k => (b k : ℝ)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (C i k : ℝ))))) →
    let rs := LemmaOriginalDecode.payload N d C b lambda
    let raw := Conway.Shared.convexBinaryCodec [N,d,p] [] rs
    let S := max 2 (2*(Conway.Shared.convexBinaryCodec [N,d] [] rs).length)
    let L := Ct*(S+p+2)^kt
    let A := 10^6*(S+3)^4
    let P := 2*(p+S+3)+8*(1000*(S+1)^4)+4*S+32
    let cap := Ci*(A+1)^ki+Co*(L+P+1)^ko+Ce*(L+P+1)^ke
    ∃ (terminal : Fin d → ℚ) (transactions : LemmaRawSolver.Transcript),
      LemmaRawSolver.solveRaw Ri Ci ki Ro Co ko Re Ce ke pi po pe raw =
        some (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal),transactions) ∧
      (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ Ct*(2*raw.length+p+4)^kt ∧
      (transactions.map (fun t => t.2.2.2)).sum ≤ (d+1)*(3*N+2*d+6)*cap ∧
      (transactions.map (fun t => t.2.2.1.length)).sum ≤ (d+1)*(3*N+2*d+6)*(A+L+cap) ∧
      (∀ t ∈ transactions,
        (t.1 = 0 → Conway.Shared.convexBitRuns Ri pi t.2.1 t.2.2.1 t.2.2.2) ∧
        (t.1 = 1 → Conway.Shared.convexBitRuns Ro po t.2.1 t.2.2.1 t.2.2.2) ∧
        (t.1 = 2 → Conway.Shared.convexBitRuns Re pe t.2.1 t.2.2.1 t.2.2.2)) ∧
      ∀ root : EuclideanSpace ℝ (Fin d),
        (∀ k, ∑ i : Fin N, ((C i k : ℝ)-(b k : ℝ))*(lambda i : ℝ)*
          Real.exp (∑ l, (C i l : ℝ)*root l) = 0) →
        ‖WithLp.toLp 2 (fun j => (terminal j : ℝ))-root‖ ≤ 1/(4*(2 : ℝ)^p) := by
  obtain ⟨Ri,Ci,ki,Ro,Co,ko,Re,Ce,ke,pi,po,pe,Ct,kt,hCt,hsolve⟩ :=
    LemmaDecodedSolver.actual_decoded_backend_solver analytic bits basis auxiliary accuracy charts stages
      traceSize chosen fixed roundTrips
  refine ⟨Ri,Ci,ki,Ro,Co,ko,Re,Ce,ke,pi,po,pe,Ct,kt,hCt,?_⟩
  intro N d p C b lambda hN hlambda hb
  let rs := LemmaOriginalDecode.payload N d C b lambda
  let raw := Conway.Shared.convexBinaryCodec [N,d,p] [] rs
  let S := max 2 (2*(Conway.Shared.convexBinaryCodec [N,d] [] rs).length)
  let Q := LemmaOriginalPacket.commonDen rs
  let a : Fin N → Fin d → ℤ := fun i j =>
    LemmaOriginalPacket.scaledNumerator Q (C i j)-LemmaOriginalPacket.scaledNumerator Q (b j)
  let v : Fin N → Fin d → ℚ := fun i j => C i j-b j
  obtain ⟨hS,hNS,hdS,hSL,hQ,hQb,ha,hv,hlambdaBounds⟩ :=
    LemmaOriginalPacket.actual_packet_normalization analytic N d C b lambda
  have hzero := LemmaOriginalPacket.original_packet_interior N d C b hb
  obtain ⟨T,states,queries,terminal,transactions,hcall,hTd,hfinal,htime,hwidth,hfields,hruns,herror⟩ :=
    hsolve N d S Q p a v lambda hS hN hNS hdS hQ hQb ha hv hlambdaBounds hlambda hzero
  refine ⟨terminal,transactions,?_,?_,htime,hwidth,hruns,?_⟩
  · rw [LemmaRawSolver.raw_solver_on_packet roundTrips]
    rw [hcall]
    rfl
  · have hrawSize := LemmaRawSolver.raw_normalization_size analytic N d p C b lambda
    change S ≤ 2*raw.length+2 at hrawSize
    have hbase : S+p+2 ≤ 2*raw.length+p+4 := by omega
    exact hfinal.trans (Nat.mul_le_mul_left Ct (Nat.pow_le_pow_left hbase kt))
  · intro root hroot
    apply herror root
    have hn := (LemmaOriginalPacket.translated_weighted_moment N d
      (fun i k => (C i k : ℝ)) (fun k => (b k : ℝ)) (fun i => (lambda i : ℝ))
      (fun k => root k)).mp hroot
    have hscalar (k : Fin d) :
        (∑ i : Fin N, ((lambda i : ℝ)*Real.exp (∑ l, (v i l : ℝ)*root l))*(v i k : ℝ)) = 0 := by
      have he (i : Fin N) (j : Fin d) : (v i j : ℝ) = (C i j : ℝ)-(b j : ℝ) := by
        dsimp only [v]
        push_cast
        rfl
      simp_rw [he]
      convert hn k using 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    ext k
    simpa using hscalar k

#print axioms original_packet_accuracy_and_backends

end LemmaOriginalCorollary

namespace LemmaOriginalPacketRegistration
lemma shared_solver_eq
    (Ri Ci ki Ro Co ko Re Ce ke : ℕ)
    (pi : LemmaDecodedFamily.Program Ri) (po : LemmaDecodedFamily.Program Ro)
    (pe : LemmaDecodedFamily.Program Re) (word : List Bool) :
    Conway.Shared.convexOriginalPacketSolver Ri Ci ki Ro Co ko Re Ce ke pi po pe word =
      LemmaRawSolver.solveRaw Ri Ci ki Ro Co ko Re Ce ke pi po pe word := by
  rfl
end LemmaOriginalPacketRegistration

theorem Conway.Proofs.convexOriginalPacketAccuracyAndBackends
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (auxiliary : Conway.Targets.convexAuxiliaryMatrixInputBounds)
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (charts : Conway.Targets.convexComputedNormalChartAndCalls)
    (stages : Conway.Targets.convexComputedStageRealizationAndCallCount)
    (traceSize : Conway.Targets.convexRecursiveTraceAccuracyAndSize)
    (chosen : Conway.Targets.convexComputedRecursionTerminationAndTrace)
    (fixed : Conway.Targets.convexFixedBackendResponses)
    (roundTrips : Conway.Targets.convexBackendReplyRoundTrips) :
    Conway.Targets.convexOriginalPacketAccuracyAndBackends := by
  unfold Conway.Targets.convexOriginalPacketAccuracyAndBackends
  simpa only [LemmaOriginalPacketRegistration.shared_solver_eq,LemmaOriginalDecode.payload] using
    LemmaOriginalCorollary.original_packet_accuracy_and_backends analytic bits basis auxiliary accuracy charts stages traceSize chosen fixed roundTrips

#print axioms Conway.Proofs.convexOriginalPacketAccuracyAndBackends
