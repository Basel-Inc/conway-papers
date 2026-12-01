import ConwayLane.Nla.Lemmas

open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000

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

namespace LemmaStageRank

lemma augmented_span_top_iff (n q : ℕ) (h : Fin n → EuclideanSpace ℝ (Fin q)) :
    Submodule.span ℝ (Set.range (fun i : Fin n =>
      (Fin.cases (1 : ℝ) (fun k : Fin q => h i k) : Fin (q+1) → ℝ))) = ⊤ ↔
      affineSpan ℝ (Set.range h) = ⊤ := by
  classical
  let lift : EuclideanSpace ℝ (Fin q) → Fin (q+1) → ℝ :=
    fun z => Fin.cases 1 (fun k => z k)
  let aug := fun i => lift (h i)
  let U := Submodule.span ℝ (Set.range aug)
  constructor
  · intro hu
    change U = ⊤ at hu
    apply top_unique
    intro z _
    have hz : lift z ∈ U := by rw [hu]; trivial
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    have hsum : ∑ i, c i = 1 := by
      have hh := congrFun hc 0
      simpa [aug,lift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
    have hvalue : ∑ i, c i • h i = z := by
      ext k
      have hh := congrFun hc k.succ
      simpa [aug,lift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
    have hm := affineCombination_mem_affineSpan (s := Finset.univ)
      (by simpa using hsum) h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by simpa using hsum)] at hm
    simpa only [hvalue] using hm
  · intro hf
    let T : AffineSubspace ℝ (EuclideanSpace ℝ (Fin q)) :=
      { carrier := {z | lift z ∈ U}
        smul_vsub_vadd_mem' := by
          intro c z₁ z₂ z₃ h₁ h₂ h₃
          change lift (c • (z₁-z₂)+z₃) ∈ U
          have he : lift (c • (z₁-z₂)+z₃) = c • (lift z₁-lift z₂)+lift z₃ := by
            funext k
            refine Fin.cases ?_ (fun j => ?_) k <;>
              simp [lift,Pi.smul_apply,smul_eq_mul] <;> ring
          rw [he]
          exact U.add_mem (U.smul_mem c (U.sub_mem h₁ h₂)) h₃ }
    have hle : affineSpan ℝ (Set.range h) ≤ T := by
      apply affineSpan_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self i)
    have hall (z : EuclideanSpace ℝ (Fin q)) : lift z ∈ U := by
      apply hle
      rw [hf]
      trivial
    apply top_unique
    intro w _
    have he : w = w 0 • lift 0 + (lift (WithLp.toLp 2 (fun k => w k.succ))-lift 0) := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp [lift,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact U.add_mem (U.smul_mem (w 0) (hall 0)) (U.sub_mem (hall _) (hall 0))

#print axioms augmented_span_top_iff
end LemmaStageRank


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

lemma floor_grid_error (F : ℕ) (x : ℚ) :
    abs ((Int.floor (x*(2 : ℚ)^F) : ℚ)/(2 : ℚ)^F-x) ≤ 1/(2 : ℚ)^F := by
  have hp : (0 : ℚ) < 2^F := by positivity
  have hlo : (Int.floor (x*(2 : ℚ)^F) : ℚ) ≤ x*(2 : ℚ)^F := Int.floor_le _
  have hhi : x*(2 : ℚ)^F < (Int.floor (x*(2 : ℚ)^F) : ℚ)+1 := Int.lt_floor_add_one _
  have hle : (Int.floor (x*(2 : ℚ)^F) : ℚ)/(2 : ℚ)^F ≤ x := (div_le_iff₀ hp).mpr hlo
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
  apply (le_div_iff₀ hp).mpr
  have hh : ((Int.floor (x*(2 : ℚ)^F) : ℚ)/(2 : ℚ)^F)*(2 : ℚ)^F =
      (Int.floor (x*(2 : ℚ)^F) : ℚ) := div_mul_cancel₀ _ (ne_of_gt hp)
  nlinarith

#print axioms actual_active_domain
#print axioms floor_grid_error

lemma scan_raw_finrank (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d : ℕ) (v : Fin N → Fin d → ℚ) (source : List (Fin N))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ A.det ≠ 0) :
    (Conway.Shared.convexGreedyInverseBasisData N d v source response).1.length =
      Module.finrank ℝ (Submodule.span ℝ ((fun i k => (v i k : ℝ)) '' {i | i ∈ source})) := by
  let rows := (Conway.Shared.convexGreedyInverseBasisData N d v source response).1
  have hh := LemmaComputedChart.inverse_scan_basis basis N d v source response hflag
  have hli : LinearIndependent ℝ (fun i : Fin rows.length => fun k => (v (rows.get i) k : ℝ)) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    exact hh.2.2.1
  have hm := congrArg (fun U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) =>
    U.map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap) hh.2.2.2
  rw [Submodule.map_span,Submodule.map_span,Set.image_image,Set.image_image] at hm
  change Submodule.span ℝ ((fun i k => (v i k : ℝ)) '' {i | i ∈ rows}) =
    Submodule.span ℝ ((fun i k => (v i k : ℝ)) '' {i | i ∈ source}) at hm
  have hrange : Set.range (fun i : Fin rows.length => fun k => (v (rows.get i) k : ℝ)) =
      (fun i k => (v i k : ℝ)) '' {i | i ∈ rows} := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨rows.get i,List.get_mem rows i,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
      exact ⟨j,congrArg (fun i k => (v i k : ℝ)) hj⟩
  have hd := finrank_span_eq_card hli
  rw [hrange,hm] at hd
  simpa only [Fintype.card_fin] using hd.symm

lemma computed_affine_rank (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (n q : ℕ) (h : Fin n → Fin q → ℚ) (H : Finset (Fin n))
    (response : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ)
    (hflag : ∀ m A, (response m A).1 = true ↔ A.det ≠ 0) :
    let aug : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1 (h i)
    let source := (List.finRange n).filter (fun i => decide (i ∈ H))
    (Conway.Shared.convexGreedyInverseBasisData n (q+1) aug source response).1.length = q+1 ↔
      affineSpan ℝ ((fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))) '' (H : Set (Fin n))) = ⊤ := by
  classical
  let aug : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1 (h i)
  let source := (List.finRange n).filter (fun i => decide (i ∈ H))
  let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
  let ar : Fin n → Fin (q+1) → ℝ := fun i => Fin.cases 1 (fun k => he i k)
  let U := Submodule.span ℝ (ar '' (H : Set (Fin n)))
  have hcast : (fun i k => (aug i k : ℝ)) = ar := by
    funext i k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [aug,ar,he]
  have hsource : {i : Fin n | i ∈ source} = (H : Set (Fin n)) := by
    ext i; simp [source]
  have hd := scan_raw_finrank basis n (q+1) aug source response hflag
  rw [hcast,hsource] at hd
  change (Conway.Shared.convexGreedyInverseBasisData n (q+1) aug source response).1.length =
    Module.finrank ℝ U at hd
  have htop : (Conway.Shared.convexGreedyInverseBasisData n (q+1) aug source response).1.length = q+1 ↔ U = ⊤ := by
    constructor
    · intro hh
      apply Submodule.eq_top_of_finrank_eq
      rw [← hd,hh]
      simp
    · intro hh
      rw [hd,hh]
      simp
  have hra : Set.range (fun i : Fin source.length => ar (source.get i)) = ar '' (H : Set (Fin n)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨source.get i,of_decide_eq_true (List.mem_filter.mp (List.get_mem source i)).2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      change i ∈ H at hi
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show i ∈ source by simp [source,hi])
      exact ⟨j,congrArg ar hj⟩
  have hrh : Set.range (fun i : Fin source.length => he (source.get i)) = he '' (H : Set (Fin n)) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨source.get i,of_decide_eq_true (List.mem_filter.mp (List.get_mem source i)).2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      change i ∈ H at hi
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show i ∈ source by simp [source,hi])
      exact ⟨j,congrArg he hj⟩
  have hiff := LemmaStageRank.augmented_span_top_iff source.length q (fun i => he (source.get i))
  change Submodule.span ℝ (Set.range (fun i : Fin source.length => ar (source.get i))) = ⊤ ↔
    affineSpan ℝ (Set.range (fun i : Fin source.length => he (source.get i))) = ⊤ at hiff
  rw [hra,hrh] at hiff
  exact htop.trans hiff

#print axioms scan_raw_finrank
#print axioms computed_affine_rank

abbrev InvResponse := (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Bool × Matrix (Fin m) (Fin m) ℚ × ℕ
abbrev ObjResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) × ℕ
abbrev EvalResponse := (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
  (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) →
  ℚ × (Fin q → ℚ) × (Fin n → ℚ) × ℕ
def InvSemantic (I : InvResponse) : Prop := ∀ m A, ((I m A).1 = true ↔ A.det ≠ 0) ∧ (I m A).2.1 = A⁻¹
def ObjSemantic (O : ObjResponse) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range (fun i j => (h i j : ℝ)))) →
    ∀ z : Fin q → ℝ,
      Conway.Shared.convexShiftedObjective n q h weights shift
        (fun j => ((O n q precision h weights shift).1 j : ℝ)) ≤
      Conway.Shared.convexShiftedObjective n q h weights shift z+1/(2 : ℝ)^precision
def EvalSemantic (E : EvalResponse) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    let terms : Fin n → ℝ := fun i => (weights i : ℝ)*Real.exp
      ((shift i : ℝ)+∑ j, (h i j : ℝ)*(z j : ℝ))
    ∀ i, abs (((E n q precision h weights shift z).2.2.1 i : ℝ)-terms i/(∑ j, terms j)) ≤
      1/(2 : ℝ)^precision

lemma rational_tau_cast (n B : ℕ) :
    (((1/(64*(n : ℚ)*(2 : ℚ)^(2*B))) : ℚ) : ℝ) =
      1/(64*(n : ℝ)*((2 : ℝ)^B)^2) := by
  have hp : (2 : ℝ)^(2*B) = ((2 : ℝ)^B)^2 := by rw [← pow_mul]; congr 1; omega
  push_cast
  rw [hp]

lemma threshold_cast (tau z : ℚ) : 3*tau/2 ≤ z ↔ 3*(tau : ℝ)/2 ≤ (z : ℝ) := by
  exact_mod_cast (Iff.rfl : 3*tau/2 ≤ z ↔ 3*tau/2 ≤ z)

set_option maxRecDepth 3000 in
lemma stage_semantics
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect)
    (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (I : InvResponse) (O : ObjResponse) (E : EvalResponse)
    (hI : InvSemantic I) (hO : ObjSemantic O) (hE : EvalSemantic E)
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ)) :
    let result := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state
    Conway.Shared.convexRecursiveStage N d S p v lambda
      (fun n q precision h weights shift => (O n q precision h weights shift).1)
      (fun n q precision h weights shift z => (E n q precision h weights shift z).2.2.1)
      state result.2.1 result.1 := by
  classical
  let result := Conway.Shared.convexComputedRecursiveStageData N d S p v lambda I O E state
  let J := state.1
  let x := state.2
  let current := Conway.Shared.convexComputedNormalChartData N d v J I
  let q := current.1
  let K := current.2.1
  let P := current.2.2.1
  have chart := LemmaComputedChart.computed_chart_geometry basis N d v J I
    (fun m A => (hI m A).1) (fun m A => (hI m A).2)
  change Conway.Shared.convexCanonicalNormalChart N d q v J K P at chart
  by_cases hq : q = 0
  · have hqData := hq
    dsimp only [q,current,J] at hqData
    refine ⟨q,K,P,chart,Or.inl ⟨hq,?_,?_⟩⟩ <;>
      dsimp only [Conway.Shared.convexComputedRecursiveStageData] <;> rw [if_pos hqData]
  · have hqpos : 0 < q := by omega
    have hqData := hq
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
    have hd := actual_active_domain accuracy N d q v J K P chart hqpos hzero
    have hn : 0 < n := hd.1
    have hinj : Function.Injective active := hd.2.1
    have hactive := hd.2.2.1
    have hdomain := hd.2.2.2
    have hweights (i : Fin n) : 0 < weights i := hlambda (active i)
    let raw := (O n q pOBJ h weights shift).1
    let numerator : Fin q → ℤ := fun k => Int.floor (raw k*(2 : ℚ)^F)
    let rounded : Fin q → ℚ := fun k => (numerator k : ℚ)/(2 : ℚ)^F
    let approximate := (E n q pEVAL h weights shift rounded).2.2.1
    let tau : ℚ := 1/(64*(n : ℚ)*(2 : ℚ)^(2*B))
    let H := Finset.univ.filter (fun i : Fin n => 3*tau/2 ≤ approximate i)
    let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
    let aug : Fin n → Fin (q+1) → ℚ := fun i => Fin.cases 1 (h i)
    let heavySource := (List.finRange n).filter (fun i => decide (i ∈ H))
    let rankData := Conway.Shared.convexGreedyInverseBasisData n (q+1) aug heavySource I
    let u : Fin d → ℚ := fun i => ∑ k, K i k*rounded k
    let objectiveInput := Conway.Shared.convexBinaryCodec [n,q,pOBJ] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++ List.ofFn weights ++ List.ofFn shift)
    let evaluationInput := Conway.Shared.convexBinaryCodec [n,q,pEVAL] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++ List.ofFn weights ++
        List.ofFn shift ++ List.ofFn rounded)
    have hraw := hO n q pOBJ h weights shift hn hweights hdomain
    have heval := hE n q pEVAL h weights shift rounded hn hweights
    have htau : (tau : ℝ) = 1/(64*(n : ℝ)*((2 : ℝ)^B)^2) := rational_tau_cast n B
    have hH : H = Finset.univ.filter (fun i : Fin n =>
        3*(1/(64*(n : ℝ)*((2 : ℝ)^B)^2))/2 ≤ (approximate i : ℝ)) := by
      ext i
      simp only [H,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [← htau]
      exact threshold_cast tau (approximate i)
    dsimp only [B] at hH
    have hrank : rankData.1.length = q+1 ↔ affineSpan ℝ (he '' (H : Set (Fin n))) = ⊤ :=
      computed_affine_rank basis n q h H I (fun m A => (hI m A).1)
    have hqueries : result.2.1 = [objectiveInput,evaluationInput] := by
      dsimp only [result,Conway.Shared.convexComputedRecursiveStageData]
      rw [if_neg hqData]
      split_ifs <;> rfl
    refine ⟨q,K,P,chart,Or.inr ?_⟩
    refine ⟨hqpos,n,active,raw,rounded,numerator,approximate,hn,hinj,hactive,
      rfl,rfl,hqueries,hraw,?_,?_,heval,?_⟩
    · intro k; rfl
    · intro k; exact floor_grid_error F (raw k)
    · by_cases hf : rankData.1.length = q+1
      · left
        refine ⟨?_,?_⟩
        · simpa only [← hH] using hrank.mp hf
        · dsimp only [Conway.Shared.convexComputedRecursiveStageData]
          rw [if_neg hqData]
          split_ifs with hd
          · rfl
          · exact False.elim (hd hf)
      · right
        let nextJ := J ∪ H.image active
        let child := Conway.Shared.convexComputedNormalChartData N d v nextJ I
        have hc := LemmaComputedChart.computed_chart_geometry basis N d v nextJ I
          (fun m A => (hI m A).1) (fun m A => (hI m A).2)
        refine ⟨?_,child.1,child.2.1,child.2.2.1,?_,?_⟩
        · simpa only [← hH] using (fun hh => hf (hrank.mpr hh))
        · simpa only [← hH] using hc
        · dsimp only [Conway.Shared.convexComputedRecursiveStageData]
          rw [if_neg hqData]
          split_ifs with hd
          · exact False.elim (hf hd)
          · rw [← hH]

#print axioms stage_semantics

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

theorem computedStageRealizationAndCallCount
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect) :
    Conway.Targets.convexComputedStageRealizationAndCallCount := by
  intro N d S p v lambda I O E hS hN hNS hd hlambda hzero hI hO hE state
  refine ⟨stage_semantics accuracy basis N d S p v lambda I O E hI hO hE hlambda hzero state,?_⟩
  exact stage_counts basis N d S p v lambda I O E (fun m A => (hI m A).1) state

#print axioms computedStageRealizationAndCallCount

end LemmaComputedStage

theorem Conway.Proofs.convexComputedStageRealizationAndCallCount
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (basis : Conway.Targets.convexGreedyRationalBasisCorrect) :
    Conway.Targets.convexComputedStageRealizationAndCallCount :=
  LemmaComputedStage.computedStageRealizationAndCallCount accuracy basis

#print axioms Conway.Proofs.convexComputedStageRealizationAndCallCount


