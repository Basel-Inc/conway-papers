import ConwayLane.Nla.Lemmas

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaChartCoordinates

lemma sumPartition {r q d : ℕ} {M : Type} [AddCommMonoid M]
    (pivot : Fin r → Fin d) (free : Fin q → Fin d)
    (hp : Function.Injective pivot) (hf : Function.Injective free)
    (hd : Disjoint (Set.range pivot) (Set.range free))
    (hc : Set.range pivot ∪ Set.range free = Set.univ) (f : Fin d → M) :
    (∑ k, f k) = (∑ i, f (pivot i)) + ∑ j, f (free j) := by
  classical
  have hcover : Finset.univ.image pivot ∪ Finset.univ.image free = Finset.univ := by
    apply Finset.coe_injective
    simpa only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hc
  have hdisjoint : Disjoint (Finset.univ.image pivot) (Finset.univ.image free) := by
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hk2
    exact Set.disjoint_left.mp hd ⟨i, hi⟩ ⟨j, hj⟩
  have hps : (∑ k ∈ Finset.univ.image pivot, f k) = ∑ i : Fin r, f (pivot i) :=
    Finset.sum_image (fun _ _ _ _ h => hp h)
  have hfs : (∑ k ∈ Finset.univ.image free, f k) = ∑ j : Fin q, f (free j) :=
    Finset.sum_image (fun _ _ _ _ h => hf h)
  calc
    _ = (∑ k ∈ Finset.univ.image pivot, f k) + ∑ k ∈ Finset.univ.image free, f k := by
      rw [← Finset.sum_union hdisjoint, hcover]
    _ = _ := by rw [hps, hfs]

lemma graphKernelCoordinates {r q d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℝ) (K : Matrix (Fin d) (Fin q) ℝ)
    (pivot : Fin r → Fin d) (free : Fin q → Fin d)
    (hp : Function.Injective pivot) (hf : Function.Injective free)
    (hd : Disjoint (Set.range pivot) (Set.range free))
    (hc : Set.range pivot ∪ Set.range free = Set.univ)
    (hC : Matrix.det (fun i j => A i (pivot j)) ≠ 0)
    (hAK : A * K = 0) (hfree : ∀ i k, K (free i) k = if i = k then 1 else 0) :
    (∀ z : Fin q → ℝ, A.mulVec (K.mulVec z) = 0) ∧
    (∀ y : Fin d → ℝ, A.mulVec y = 0 → ∃! z : Fin q → ℝ, K.mulVec z = y) := by
  classical
  have hleft (z : Fin q → ℝ) (i : Fin q) : K.mulVec z (free i) = z i := by
    simp only [Matrix.mulVec, dotProduct, hfree]
    simp
  have hzero (z : Fin q → ℝ) : A.mulVec (K.mulVec z) = 0 := by
    rw [Matrix.mulVec_mulVec, hAK, Matrix.zero_mulVec]
  refine ⟨hzero, ?_⟩
  intro y hy
  let z : Fin q → ℝ := fun i => y (free i)
  let delta : Fin d → ℝ := y - K.mulVec z
  have hdelta : A.mulVec delta = 0 := by
    rw [Matrix.mulVec_sub, hy, hzero, sub_self]
  have hdfree (i : Fin q) : delta (free i) = 0 := by
    simp only [delta, Pi.sub_apply, hleft, z, sub_self]
  let C : Matrix (Fin r) (Fin r) ℝ := fun i j => A i (pivot j)
  have hdpivotEquation : C.mulVec (fun i => delta (pivot i)) = 0 := by
    funext i
    have hh := congrFun hdelta i
    change (∑ k, A i k * delta k) = 0 at hh
    rw [sumPartition pivot free hp hf hd hc] at hh
    simp only [hdfree, mul_zero, Finset.sum_const_zero, add_zero] at hh
    exact hh
  have hdpivot : (fun i => delta (pivot i)) = 0 := by
    have hh := congrArg (fun t : Fin r → ℝ => C⁻¹.mulVec t) hdpivotEquation
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C (isUnit_iff_ne_zero.mpr hC),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hh
    exact hh
  have hdall : delta = 0 := by
    funext k
    have hk : k ∈ Set.range pivot ∪ Set.range free := by rw [hc]; trivial
    rcases hk with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact congrFun hdpivot i
    · exact hdfree j
  have hz : K.mulVec z = y := by
    exact (sub_eq_zero.mp hdall).symm
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  funext i
  have hh := congrFun hz' (free i)
  simpa only [hleft, z] using hh

lemma orthogonalSpanRangeIff {r d : ℕ} (u : Fin r → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    y ∈ (Submodule.span ℝ (Set.range u)).orthogonal ↔ ∀ i, inner ℝ (u i) y = 0 := by
  constructor
  · intro hy i
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self i)) hy
  · intro hh
    have hle : Submodule.span ℝ (Set.range u) ≤ (ℝ ∙ y).orthogonal := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hh i)
    apply (Submodule.mem_orthogonal _ y).mpr
    intro w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hw)

lemma canonicalChartKernelRange (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    let L : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) := fun z =>
      WithLp.toLp 2 (fun i => ∑ k, (K i k : ℝ) * z k)
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
    Function.Injective L ∧ Set.range L =
      (Conway.Shared.convexOriginalNormalSpace N d vReal J : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  dsimp only [Conway.Shared.convexCanonicalNormalChart] at chart
  rcases chart with ⟨r, rows, pivot, free, hrq, hrowsInj, hrows, hspan,
    hp, hf, hdisj, hcover, hC, hkp, hkf, hP⟩
  let A : Matrix (Fin r) (Fin d) ℚ := fun i k => v (rows i) k
  let C : Matrix (Fin r) (Fin r) ℚ := fun i j => v (rows i) (pivot j)
  let F : Matrix (Fin r) (Fin q) ℚ := fun i j => v (rows i) (free j)
  have hblock : C * (C⁻¹ * F) = F := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C (isUnit_iff_ne_zero.mpr hC), Matrix.one_mul]
  have hAK : A * K = 0 := by
    ext i k
    change (∑ l, v (rows i) l * K l k) = 0
    rw [sumPartition pivot free hp hf hdisj hcover]
    simp_rw [hkp, hkf]
    have hb : (∑ j, C i j * (C⁻¹ * F) j k) = F i k := congrFun (congrFun hblock i) k
    have hsumfree : (∑ j : Fin q, v (rows i) (free j) * (if j = k then 1 else 0)) = F i k := by
      simp [F, mul_ite]
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [hsumfree, hb]
    ring
  let AR : Matrix (Fin r) (Fin d) ℝ := fun i k => (A i k : ℝ)
  let KR : Matrix (Fin d) (Fin q) ℝ := fun i k => (K i k : ℝ)
  have hAKR : AR * KR = 0 := by
    ext i k
    have hh := congrFun (congrFun hAK i) k
    have hhR : ((∑ l, A i l * K l k : ℚ) : ℝ) = 0 := by exact_mod_cast hh
    push_cast at hhR
    exact hhR
  have hfreeR (i k : Fin q) : KR (free i) k = if i = k then 1 else 0 := by
    dsimp [KR]
    rw [hkf]
    split_ifs <;> norm_num
  have hCR : Matrix.det (fun i j => AR i (pivot j)) ≠ 0 := by
    have hcast : (C.det : ℝ) =
        Matrix.det (fun i j => AR i (pivot j)) :=
      (Rat.castHom ℝ).map_det C
    rw [← hcast]
    exact_mod_cast hC
  have hgraph := graphKernelCoordinates AR KR pivot free hp hf hdisj hcover hCR hAKR hfreeR
  let L : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) := fun z => WithLp.toLp 2 (KR.mulVec z)
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  have hnormal (y : EuclideanSpace ℝ (Fin d)) :
      y ∈ Conway.Shared.convexOriginalNormalSpace N d vReal J ↔
        AR.mulVec (fun k => y k) = 0 := by
    dsimp only [Conway.Shared.convexOriginalNormalSpace]
    rw [← hspan, orthogonalSpanRangeIff]
    constructor
    · intro hh
      funext i
      have hi := hh i
      simpa only [vReal, AR, A, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Pi.star_apply, star_trivial, Pi.zero_apply, mul_comm] using hi
    · intro hh i
      have hi := congrFun hh i
      simpa only [vReal, AR, A, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Pi.star_apply, star_trivial, Pi.zero_apply, mul_comm] using hi
  change Function.Injective L ∧ Set.range L =
    (Conway.Shared.convexOriginalNormalSpace N d vReal J : Set _)
  constructor
  · intro z z' heq
    have hinj : Function.Injective KR.mulVec := by
      intro a b hab
      funext k
      have hh := congrFun hab (free k)
      simpa [Matrix.mulVec, dotProduct, hfreeR] using hh
    apply hinj
    exact congrArg (fun y : EuclideanSpace ℝ (Fin d) => WithLp.ofLp y) heq
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (hnormal (L z)).mpr (hgraph.1 z)
    · intro hy
      obtain ⟨z, hz, _⟩ := hgraph.2 (fun k => y k) ((hnormal y).mp hy)
      refine ⟨z, ?_⟩
      exact congrArg (WithLp.toLp 2) hz

lemma canonicalChartDimension (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    Module.finrank ℝ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) J) = q := by
  classical
  let V := Conway.Shared.convexOriginalNormalSpace N d
    (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) J
  let L : (Fin q → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z => WithLp.toLp 2 (fun i => ∑ k, (K i k : ℝ) * z k)
      map_add' := by
        intro z w
        ext i
        change (∑ k, (K i k : ℝ) * (z k + w k)) =
          (∑ k, (K i k : ℝ) * z k) + ∑ k, (K i k : ℝ) * w k
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        ext i
        change (∑ k, (K i k : ℝ) * (c * z k)) = c * ∑ k, (K i k : ℝ) * z k
        simp_rw [mul_left_comm (K i _ : ℝ) c]
        rw [Finset.mul_sum] }
  have hcoordinates := canonicalChartKernelRange N d q v J K P chart
  have hinj : Function.Injective L := hcoordinates.1
  have hrange : Set.range L = (V : Set (EuclideanSpace ℝ (Fin d))) := hcoordinates.2
  let LV : (Fin q → ℝ) →ₗ[ℝ] V := L.codRestrict V (by
    intro z
    change L z ∈ (V : Set (EuclideanSpace ℝ (Fin d)))
    rw [← hrange]
    exact Set.mem_range_self z)
  have hbij : Function.Bijective LV := by
    constructor
    · intro z w h
      apply hinj
      exact congrArg Subtype.val h
    · intro y
      obtain ⟨z, hz⟩ := (hrange.symm ▸ y.property : (y : EuclideanSpace ℝ (Fin d)) ∈ Set.range L)
      refine ⟨z, ?_⟩
      exact Subtype.ext hz
  have hdim := (LinearEquiv.ofBijective LV hbij).finrank_eq
  simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] using hdim.symm

lemma originalNormalAntiMono (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (J J' : Finset (Fin N)) (hJJ' : J ⊆ J') :
    Conway.Shared.convexOriginalNormalSpace N d v J' ≤
      Conway.Shared.convexOriginalNormalSpace N d v J := by
  dsimp only [Conway.Shared.convexOriginalNormalSpace]
  apply Submodule.orthogonal_le
  apply Submodule.span_mono
  exact Set.image_mono (fun _ hi => hJJ' hi)

lemma canonicalChartAddedRowDropsDimension (N d q : ℕ)
    (v : Fin N → Fin d → ℚ) (J J' : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hJJ' : J ⊆ J') (i : Fin N) (hi : i ∈ J')
    (hprojected : (fun k => (∑ l, v i l * K l k : ℚ)) ≠ 0) :
    Module.finrank ℝ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) J') <
    Module.finrank ℝ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) J) := by
  classical
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let V' := Conway.Shared.convexOriginalNormalSpace N d vReal J'
  obtain ⟨k, hk⟩ : ∃ k : Fin q, (∑ l, v i l * K l k : ℚ) ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hprojected
    funext k
    exact hh k
  let L : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) := fun z =>
    WithLp.toLp 2 (fun j => ∑ t, (K j t : ℝ) * z t)
  let z : Fin q → ℝ := fun t => if t = k then 1 else 0
  let y := L z
  have hcoordinates := canonicalChartKernelRange N d q v J K P chart
  have hyV : y ∈ V := by
    have hrange : Set.range L = (V : Set (EuclideanSpace ℝ (Fin d))) := hcoordinates.2
    change y ∈ (V : Set (EuclideanSpace ℝ (Fin d)))
    rw [← hrange]
    exact Set.mem_range_self z
  have hycoord (j : Fin d) : y j = (K j k : ℝ) := by
    change (∑ t, (K j t : ℝ) * (if t = k then 1 else 0)) = _
    simp [mul_ite]
  have hinner : inner ℝ (vReal i) y = ((∑ l, v i l * K l k : ℚ) : ℝ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      star_trivial, hycoord, vReal]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hyNotV' : y ∉ V' := by
    intro hy
    have hrow : vReal i ∈ Submodule.span ℝ (vReal '' (J' : Set (Fin N))) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    have hzero : inner ℝ (vReal i) y = 0 :=
      Submodule.inner_right_of_mem_orthogonal hrow hy
    rw [hinner] at hzero
    exact hk (by exact_mod_cast hzero)
  have hle : V' ≤ V := originalNormalAntiMono N d vReal J J' hJJ'
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_iff_le_not_ge.mpr
  exact ⟨hle, fun h => hyNotV' (h hyV)⟩

#print axioms sumPartition
#print axioms graphKernelCoordinates
#print axioms canonicalChartKernelRange
#print axioms canonicalChartDimension
#print axioms originalNormalAntiMono
#print axioms canonicalChartAddedRowDropsDimension

end LemmaChartCoordinates


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaNormalProjector

lemma pivotRowGramNonsingular (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℝ)
    (pivot : Fin r → Fin d)
    (hC : Matrix.det (fun i j => A i (pivot j)) ≠ 0) :
    (A * A.transpose).det ≠ 0 := by
  classical
  let restrict : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
    { toFun := fun x j => x (pivot j)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hRaw : LinearIndependent ℝ (fun i => A i) := by
    apply LinearIndependent.of_comp restrict
    exact Matrix.linearIndependent_rows_of_det_ne_zero hC
  let u : Fin r → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (A i)
  have hEuclidean : LinearIndependent ℝ u := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
    exact hRaw
  have hGram : Matrix.gram ℝ u = A * A.transpose := by
    ext i j
    simp only [Matrix.gram, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply, u]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← hGram]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hEuclidean

lemma normalProjectorKernelAndResidual (r d : ℕ)
    (A : Matrix (Fin r) (Fin d) ℝ) (hG : (A * A.transpose).det ≠ 0) :
    let P : Matrix (Fin d) (Fin d) ℝ :=
      1 - A.transpose * (A * A.transpose)⁻¹ * A
    ∀ y : Fin d → ℝ,
      A.mulVec (P.mulVec y) = 0 ∧
      (∀ z : Fin d → ℝ, A.mulVec z = 0 → dotProduct (y - P.mulVec y) z = 0) := by
  classical
  dsimp only
  let G := A * A.transpose
  let B := A.transpose * G⁻¹ * A
  have hAB : A * B = A := by
    dsimp only [B]
    calc
      _ = G * G⁻¹ * A := by dsimp only [G]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG), Matrix.one_mul]
  intro y
  have hPy : (1 - B).mulVec y = y - B.mulVec y := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · change A.mulVec ((1 - B).mulVec y) = 0
    rw [Matrix.mulVec_mulVec]
    have hh : A * (1 - B) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hAB, sub_self]
    rw [hh, Matrix.zero_mulVec]
  · intro z hz
    change dotProduct (y - (1 - B).mulVec y) z = 0
    rw [hPy, sub_sub_cancel]
    change dotProduct ((A.transpose * G⁻¹ * A).mulVec y) z = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
      Matrix.dotProduct_transpose_mulVec, hz]
    simp

lemma ratMatrixInverseCast (r : ℕ) (A : Matrix (Fin r) (Fin r) ℚ)
    (hA : A.det ≠ 0) :
    (A⁻¹).map (Rat.castHom ℝ) = (A.map (Rat.castHom ℝ))⁻¹ := by
  classical
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]
  simp

lemma canonicalChartProjectorFormula (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ)
    (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    ∃ (r : ℕ) (rows : Fin r → Fin N),
      (let A : Matrix (Fin r) (Fin d) ℝ := fun i j => (v (rows i) j : ℝ)
       (A * A.transpose).det ≠ 0 ∧
       P.map (Rat.castHom ℝ) = 1 - A.transpose * (A * A.transpose)⁻¹ * A) ∧
      Submodule.span ℝ (Set.range (fun i =>
        WithLp.toLp 2 (fun k => (v (rows i) k : ℝ)))) =
      Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) ''
        (J : Set (Fin N))) := by
  classical
  rcases chart with ⟨r, rows, pivot, free, hrq, hrowsInj, hrows, hspan,
    hp, hf, hdisj, hcover, hC, hkp, hkf, hP⟩
  let A : Matrix (Fin r) (Fin d) ℚ := fun i k => v (rows i) k
  let AR : Matrix (Fin r) (Fin d) ℝ := fun i k => (A i k : ℝ)
  let C : Matrix (Fin r) (Fin r) ℚ := fun i j => A i (pivot j)
  have hCR : Matrix.det (fun i j => AR i (pivot j)) ≠ 0 := by
    have hh : (C.det : ℝ) = Matrix.det (fun i j => AR i (pivot j)) :=
      (Rat.castHom ℝ).map_det C
    rw [← hh]
    exact_mod_cast hC
  have hGR : (AR * AR.transpose).det ≠ 0 := pivotRowGramNonsingular r d AR pivot hCR
  have hGramCast : (A * A.transpose).map (Rat.castHom ℝ) = AR * AR.transpose := by
    ext i j
    change ((∑ k, A i k * A j k : ℚ) : ℝ) = ∑ k, (A i k : ℝ) * (A j k : ℝ)
    push_cast
    rfl
  have hGq : (A * A.transpose).det ≠ 0 := by
    have hh : (((A * A.transpose).det : ℚ) : ℝ) = (AR * AR.transpose).det := by
      calc
        _ = ((A * A.transpose).map (Rat.castHom ℝ)).det := (Rat.castHom ℝ).map_det _
        _ = _ := congrArg Matrix.det hGramCast
    intro heq
    apply hGR
    rw [← hh, heq]
    norm_num
  refine ⟨r, rows, ⟨hGR, ?_⟩, hspan⟩
  rw [hP]
  change (1 - A.transpose * (A * A.transpose)⁻¹ * A).map (Rat.castHom ℝ) = _
  have hsub : (1 - A.transpose * (A * A.transpose)⁻¹ * A).map (Rat.castHom ℝ) =
      1 - (A.transpose * (A * A.transpose)⁻¹ * A).map (Rat.castHom ℝ) := by
    ext i j
    change (((if i = j then 1 else 0) - (A.transpose * (A * A.transpose)⁻¹ * A) i j : ℚ) : ℝ) =
      (if i = j then 1 else 0) - ((A.transpose * (A * A.transpose)⁻¹ * A) i j : ℝ)
    split_ifs <;> push_cast <;> rfl
  rw [hsub, Matrix.map_mul, Matrix.map_mul, ratMatrixInverseCast r _ hGq, hGramCast]
  rfl

#print axioms pivotRowGramNonsingular
#print axioms normalProjectorKernelAndResidual
#print axioms ratMatrixInverseCast
#print axioms canonicalChartProjectorFormula

end LemmaNormalProjector


namespace LemmaCanonicalProjectorBridge

lemma canonicalChartOrthogonalDecomposition (N d q : ℕ)
    (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    let V := Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) J
    ∀ y : EuclideanSpace ℝ (Fin d),
      let py := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun k => y k))
      py ∈ V ∧ y - py ∈ V.orthogonal := by
  classical
  dsimp only
  obtain ⟨r, rows, ⟨hGram, hFormula⟩, hspan⟩ :=
    LemmaNormalProjector.canonicalChartProjectorFormula N d q v J K P chart
  let A : Matrix (Fin r) (Fin d) ℝ := fun i j => (v (rows i) j : ℝ)
  let PR : Matrix (Fin d) (Fin d) ℝ := P.map (Rat.castHom ℝ)
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  have hnormal (y : EuclideanSpace ℝ (Fin d)) :
      y ∈ V ↔ A.mulVec (fun k => y k) = 0 := by
    dsimp only [V, Conway.Shared.convexOriginalNormalSpace]
    rw [← hspan, LemmaChartCoordinates.orthogonalSpanRangeIff]
    constructor
    · intro hh
      funext i
      have hi := hh i
      simpa only [A, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, star_trivial, Pi.zero_apply, mul_comm] using hi
    · intro hh i
      have hi := congrFun hh i
      simpa only [A, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, star_trivial, Pi.zero_apply, mul_comm] using hi
  intro y
  let py := WithLp.toLp 2 (PR.mulVec (fun k => y k))
  change py ∈ V ∧ y - py ∈ V.orthogonal
  have hkernel : A.mulVec (PR.mulVec (fun k => y k)) = 0 := by
    change A.mulVec ((P.map (Rat.castHom ℝ)).mulVec (fun k => y k)) = 0
    rw [hFormula]
    exact (LemmaNormalProjector.normalProjectorKernelAndResidual r d A hGram (fun k => y k)).1
  constructor
  · exact (hnormal py).mpr hkernel
  · apply (Submodule.mem_orthogonal V (y - py)).mpr
    intro z hz
    have hzKernel := (hnormal z).mp hz
    have hzero : dotProduct ((fun k => y k) - PR.mulVec (fun k => y k))
        (fun k => z k) = 0 := by
      change dotProduct ((fun k => y k) - (P.map (Rat.castHom ℝ)).mulVec (fun k => y k)) _ = 0
      rw [hFormula]
      exact (LemmaNormalProjector.normalProjectorKernelAndResidual r d A hGram
        (fun k => y k)).2 (fun k => z k) hzKernel
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_sub,
      dotProduct, Pi.sub_apply, Pi.star_apply, star_trivial, py] using hzero

#print axioms canonicalChartOrthogonalDecomposition

end LemmaCanonicalProjectorBridge


namespace LemmaCanonicalProjectorBridge

lemma canonicalNestedIncrementOrthogonal (N d q q' : ℕ)
    (v : Fin N → Fin d → ℚ) (J J' : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v J' K' P')
    (hJJ' : J ⊆ J') :
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
    let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
    let V' := Conway.Shared.convexOriginalNormalSpace N d vReal J'
    ∀ x u : EuclideanSpace ℝ (Fin d), x ∈ V.orthogonal →
      x + (WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun k => u k)) -
        WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun k => u k))) ∈ V'.orthogonal := by
  classical
  dsimp only
  intro x u hx
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let V' := Conway.Shared.convexOriginalNormalSpace N d vReal J'
  let pu := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun k => u k))
  let pu' := WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun k => u k))
  have hmono : V' ≤ V := LemmaChartCoordinates.originalNormalAntiMono N d vReal J J' hJJ'
  have hx' : x ∈ V'.orthogonal := Submodule.orthogonal_le hmono hx
  have hp : u - pu ∈ V.orthogonal :=
    (canonicalChartOrthogonalDecomposition N d q v J K P chart u).2
  have hp' : u - pu' ∈ V'.orthogonal :=
    (canonicalChartOrthogonalDecomposition N d q' v J' K' P' chart' u).2
  have hdiff : pu - pu' ∈ V'.orthogonal := by
    have hh := V'.orthogonal.sub_mem hp' (Submodule.orthogonal_le hmono hp)
    convert hh using 1 <;> abel
  exact V'.orthogonal.add_mem hx' hdiff

#print axioms canonicalNestedIncrementOrthogonal

end LemmaCanonicalProjectorBridge


namespace LemmaActualStep

lemma continuedStepPreservesOrthogonal (N d S p : ℕ)
    (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (state next : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle state queries (Sum.inl next))
    (hparent : WithLp.toLp 2 (fun k => (state.2 k : ℝ)) ∈
      (Conway.Shared.convexOriginalNormalSpace N d
        (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) state.1).orthogonal) :
    WithLp.toLp 2 (fun k => (next.2 k : ℝ)) ∈
      (Conway.Shared.convexOriginalNormalSpace N d
        (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) next.1).orthogonal := by
  classical
  rcases state with ⟨J, x⟩
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q, K, P, chart, branch⟩
  rcases branch with ⟨hq, hqueries, hresult⟩ | ⟨hq, n, active, raw, rounded,
    numerator, approximate, hn, hinj, hactive, hraw, happroximate, hqueries,
    hobjective, hgrid, hround, hprobability, hbranch⟩
  · cases hresult
  rcases hbranch with ⟨hfull, hresult⟩ | ⟨hdeficient, q', K', P', chart', hresult⟩
  · cases hresult
  have hnext := Sum.inl.inj hresult
  rw [hnext]
  let nextJ : Finset (Fin N) := J ∪
    (Finset.univ.filter (fun i : Fin n =>
      3 * (1 / (64 * (n : ℝ) * ((2 : ℝ) ^ (1000 * (S + 1) ^ 4)) ^ 2)) / 2 ≤
        (approximate i : ℝ))).image active
  let u : Fin d → ℚ := fun i => ∑ k, K i k * rounded k
  have hpreserved := LemmaCanonicalProjectorBridge.canonicalNestedIncrementOrthogonal
    N d q q' v J nextJ K P K' P' chart chart' Finset.subset_union_left
    (WithLp.toLp 2 (fun k => (x k : ℝ)))
    (WithLp.toLp 2 (fun k => (u k : ℝ))) hparent
  convert hpreserved using 1
  ext i
  change ((x i + ∑ j, (P i j - P' i j) * u j : ℚ) : ℝ) =
    (x i : ℝ) + ((∑ j, (P i j : ℝ) * (u j : ℝ)) -
      ∑ j, (P' i j : ℝ) * (u j : ℝ))
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib]

#print axioms continuedStepPreservesOrthogonal

end LemmaActualStep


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


namespace LemmaActualStepRank

lemma prescribedHeavySetNonempty
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (S n : ℕ) (hS : 2 ≤ S) (hn : 0 < n) (hnS : n ≤ S)
    (weight score : Fin n → ℝ) (approximate : Fin n → ℚ)
    (hweight : ∀ i, 0 < weight i)
    (heval : ∀ i, abs ((approximate i : ℝ) -
      weight i * Real.exp (score i) / ∑ j, weight j * Real.exp (score j)) ≤
        1 / (2 : ℝ) ^ (2 * (1000 * (S + 1) ^ 4) + S + 8)) :
    (Finset.univ.filter (fun i : Fin n =>
      3 * (1 / (64 * (n : ℝ) * ((2 : ℝ) ^ (1000 * (S + 1) ^ 4)) ^ 2)) / 2 ≤
        (approximate i : ℝ))).Nonempty := by
  classical
  rcases accuracy with ⟨_, _, _, _, threshold, _, _, _, _, _, _, _, _, _, schedule, _⟩
  rcases bits with ⟨_, _, _, _, _, _, precision, _⟩
  let B : ℕ := 1000 * (S + 1) ^ 4
  let G : ℝ := (2 : ℝ) ^ B
  let tau : ℝ := 1 / (64 * (n : ℝ) * G ^ 2)
  let mass : ℝ := ∑ j, weight j * Real.exp (score j)
  let prob : Fin n → ℝ := fun i => weight i * Real.exp (score i) / mass
  have hmass : 0 < mass := by
    apply Finset.sum_pos'
    · intro i _
      exact le_of_lt (mul_pos (hweight i) (Real.exp_pos _))
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _, mul_pos (hweight _) (Real.exp_pos _)⟩
  have hsum : ∑ i, prob i = 1 := by
    dsimp only [prob]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hmass)
  have hnonneg (i : Fin n) : 0 ≤ prob i := by
    exact div_nonneg (le_of_lt (mul_pos (hweight i) (Real.exp_pos _))) hmass.le
  have hSB : S ≤ B := by
    have hh := (Nat.le_succ S).trans (Nat.le_self_pow (by decide : 4 ≠ 0) (S + 1))
    dsimp only [B]
    omega
  have hprecision := (precision S 0 B 1 n hS hSB (by decide) (by omega) hn hnS).2
  have htol : 1 / (2 : ℝ) ^ (2 * B + S + 8) ≤ tau / 2 := by
    dsimp only [tau, G]
    have hh := (Rat.cast_le (K := ℝ)).mpr hprecision
    push_cast at hh
    exact hh
  have hG : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hsched := schedule 1 n G 1 (by decide) hn hG (by norm_num) (by norm_num)
  have hthreshold := threshold n prob (fun i => (approximate i : ℝ)) tau
    hsched.1 hsched.2.1 hnonneg hsum (fun i => (heval i).trans htol)
  exact hthreshold.1

lemma continuedStepStrictlyDropsNormalRank
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hlambda : ∀ i, 0 < lambda i)
    (state next : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle state queries (Sum.inl next)) :
    Module.finrank ℝ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) next.1) <
    Module.finrank ℝ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) state.1) := by
  classical
  rcases state with ⟨J, x⟩
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q, K, P, chart, branch⟩
  rcases branch with ⟨hq, hqueries, hresult⟩ | ⟨hq, n, active, raw, rounded,
    numerator, approximate, hn, hinj, hactive, hraw, happroximate, hqueries,
    hobjective, hgrid, hround, hprobability, hbranch⟩
  · cases hresult
  rcases hbranch with ⟨hfull, hresult⟩ | ⟨hdeficient, q', K', P', chart', hresult⟩
  · cases hresult
  have hnN : n ≤ N := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective active hinj
  have hweight (i : Fin n) : (0 : ℝ) < (lambda (active i) : ℝ) := by exact_mod_cast hlambda (active i)
  have hH := prescribedHeavySetNonempty accuracy bits S n hS hn (hnN.trans hN)
    (fun i => (lambda (active i) : ℝ))
    (fun i => ((∑ l, v (active i) l * x l : ℚ) : ℝ) +
      ∑ k, ((∑ l, v (active i) l * K l k : ℚ) : ℝ) * (rounded k : ℝ))
    approximate hweight hprobability
  obtain ⟨i, hi⟩ := hH
  have hinz : (fun k : Fin q => ∑ l, v (active i) l * K l k) ≠ 0 :=
    (hactive (active i)).mp ⟨i, rfl⟩
  have hnext := Sum.inl.inj hresult
  rw [hnext]
  apply LemmaChartCoordinates.canonicalChartAddedRowDropsDimension N d q v J _ K P chart
    Finset.subset_union_left (active i)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · exact hinz

#print axioms prescribedHeavySetNonempty
#print axioms continuedStepStrictlyDropsNormalRank

end LemmaActualStepRank


namespace LemmaReachedPrefix

lemma reachedPrefixCore
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (T : ℕ) (states : Fin (T + 1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool))
    (hstart : states 0 = (∅, 0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle (states i.castSucc) (queries i) (Sum.inl (states i.succ))) :
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
      fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
    let V := fun state : Finset (Fin N) × (Fin d → ℚ) =>
      Conway.Shared.convexOriginalNormalSpace N d vReal state.1
    T ≤ d ∧
      (∀ i, WithLp.toLp 2 (fun k => ((states i).2 k : ℝ)) ∈ (V (states i)).orthogonal) ∧
      (∀ i, Module.finrank ℝ (V (states i)) + i.val ≤ d) ∧
      (∀ i : Fin T, Module.finrank ℝ (V (states i.succ)) <
        Module.finrank ℝ (V (states i.castSucc))) ∧
      (∀ (i : Fin (T + 1)) (q : ℕ) (K : Matrix (Fin d) (Fin q) ℚ)
          (P : Matrix (Fin d) (Fin d) ℚ),
        Conway.Shared.convexCanonicalNormalChart N d q v (states i).1 K P → 0 < q →
        let h : Fin N → EuclideanSpace ℝ (Fin q) :=
          fun j => WithLp.toLp 2 (fun k => ((∑ l, v j l * K l k : ℚ) : ℝ))
        (∃ j, h j ≠ 0) ∧
        (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (h '' {j | h j ≠ 0}))) := by
  classical
  dsimp only
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  let V := fun state : Finset (Fin N) × (Fin d → ℚ) =>
    Conway.Shared.convexOriginalNormalSpace N d vReal state.1
  have hdrop (i : Fin T) : Module.finrank ℝ (V (states i.succ)) <
      Module.finrank ℝ (V (states i.castSucc)) :=
    LemmaActualStepRank.continuedStepStrictlyDropsNormalRank accuracy bits N d S p
      v lambda objectiveOracle probabilityOracle hS hN hlambda
        (states i.castSucc) (states i.succ) (queries i) (hsteps i)
  have hdimension (i : Fin (T + 1)) : Module.finrank ℝ (V (states i)) + i.val ≤ d := by
    refine Fin.induction ?_ ?_ i
    · simpa using Submodule.finrank_le (V (states 0))
    · intro j ih
      have hh := hdrop j
      change Module.finrank ℝ (V (states j.castSucc)) + j.val ≤ d at ih
      change Module.finrank ℝ (V (states j.succ)) + (j.val + 1) ≤ d
      omega
  have horthogonal (i : Fin (T + 1)) :
      WithLp.toLp 2 (fun k => ((states i).2 k : ℝ)) ∈ (V (states i)).orthogonal := by
    refine Fin.induction ?_ ?_ i
    · rw [hstart]
      convert (V (∅, 0)).orthogonal.zero_mem using 1 <;> ext k <;> norm_num
    · intro j ih
      exact LemmaActualStep.continuedStepPreservesOrthogonal N d S p v lambda
        objectiveOracle probabilityOracle (states j.castSucc) (states j.succ)
          (queries j) (hsteps j) ih
  have hT : T ≤ d := by
    have hh := hdimension (Fin.last T)
    simp only [Fin.val_last] at hh
    omega
  refine ⟨hT, horthogonal, hdimension, hdrop, ?_⟩
  intro i q K P chart hq
  exact LemmaCanonicalActiveDomain.canonicalActiveDomain accuracy N d q v
    (states i).1 K P chart hq hzero

#print axioms reachedPrefixCore

end LemmaReachedPrefix


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaCanonicalExistence

lemma selectedOriginalRowBasis (N d : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) :
    ∃ (r : ℕ) (rows : Fin r → Fin N), r ≤ d ∧ Function.Injective rows ∧
      (∀ i, rows i ∈ J) ∧
      Submodule.span ℝ (Set.range (fun i => WithLp.toLp 2 (fun k => (v (rows i) k : ℝ)))) =
        Submodule.span ℝ ((fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))) '' (J : Set (Fin N))) ∧
      LinearIndependent ℝ (fun i k => (v (rows i) k : ℝ)) := by
  classical
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  let s := vReal '' (J : Set (Fin N))
  let r := Module.finrank ℝ (Submodule.span ℝ s)
  obtain ⟨f, hmem, hspan, hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  choose rows hrows heq using hmem
  have hf : (fun i => vReal (rows i)) = f := funext heq
  have hraw : LinearIndependent ℝ (fun i k => (v (rows i) k : ℝ)) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    change LinearIndependent ℝ (fun i => vReal (rows i))
    rw [hf]
    exact hLI
  refine ⟨r, rows, ?_, ?_, hrows, ?_, hraw⟩
  · simpa only [r, finrank_euclideanSpace_fin] using Submodule.finrank_le (Submodule.span ℝ s)
  · intro i j hij
    apply hLI.injective
    rw [← heq i, ← heq j, hij]
  · change Submodule.span ℝ (Set.range (fun i => vReal (rows i))) = Submodule.span ℝ s
    rw [hf]
    exact hspan

lemma independentRowsHavePivot (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℝ)
    (hLI : LinearIndependent ℝ (fun i => A i)) :
    ∃ pivot : Fin r → Fin d, Function.Injective pivot ∧
      Matrix.det (fun i j => A i (pivot j)) ≠ 0 := by
  classical
  let s : Set (Fin r → ℝ) := Set.range (fun j i => A i j)
  have hdim : Module.finrank ℝ (Submodule.span ℝ s) = r := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range A.col)) = r
    rw [← A.rank_eq_finrank_span_cols]
    simpa only [Fintype.card_fin] using hLI.rank_matrix
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  rw [hdim] at hex
  obtain ⟨f, hmem, hspan, hCols⟩ := hex
  choose pivot hpivot using hmem
  have hf : (fun j i => A i (pivot j)) = f := funext hpivot
  have hpinj : Function.Injective pivot := by
    intro i j hij
    apply hCols.injective
    rw [← hpivot i, ← hpivot j, hij]
  let C : Matrix (Fin r) (Fin r) ℝ := fun i j => A i (pivot j)
  have hC : LinearIndependent ℝ C.col := by
    change LinearIndependent ℝ (fun j i => A i (pivot j))
    rw [hf]
    exact hCols
  have hunit : IsUnit C := Matrix.linearIndependent_col_iff_isUnit.mp hC
  exact ⟨pivot, hpinj, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det C).mp hunit)⟩

lemma complementFreeIndices (r d : ℕ) (pivot : Fin r → Fin d)
    (hp : Function.Injective pivot) :
    ∃ (q : ℕ) (free : Fin q → Fin d), r + q = d ∧ Function.Injective free ∧
      Disjoint (Set.range pivot) (Set.range free) ∧
      Set.range pivot ∪ Set.range free = Set.univ := by
  classical
  let s : Finset (Fin d) := Finset.univ.image pivot
  let t : Finset (Fin d) := sᶜ
  let e : Fin t.card ≃ ↥t := (Finset.equivFinOfCardEq (rfl : t.card = t.card)).symm
  let free : Fin t.card → Fin d := fun i => (e i).val
  have hs : s.card = r := by simp [s, Finset.card_image_of_injective _ hp]
  have hrd : r ≤ d := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pivot hp
  have ht : t.card = d - r := by simp only [t, Finset.card_compl, Fintype.card_fin, hs]
  have hf : Function.Injective free := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hd : Disjoint (Set.range pivot) (Set.range free) := by
    apply Set.disjoint_left.mpr
    rintro k ⟨i, hi⟩ ⟨j, hj⟩
    have hh : free j ∉ s := Finset.mem_compl.mp (e j).property
    apply hh
    rw [hj, ← hi]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hc : Set.range pivot ∪ Set.range free = Set.univ := by
    ext k
    constructor
    · intro _
      trivial
    · intro _
      by_cases hk : k ∈ s
      · left
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk
        exact ⟨i, hi⟩
      · right
        let kt : ↥t := ⟨k, Finset.mem_compl.mpr hk⟩
        refine ⟨e.symm kt, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply kt)
  exact ⟨t.card, free, by omega, hf, hd, hc⟩

#print axioms selectedOriginalRowBasis
#print axioms independentRowsHavePivot
#print axioms complementFreeIndices

end LemmaCanonicalExistence


namespace LemmaCanonicalExistence

lemma canonicalChartExists (N d : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) :
    ∃ (q : ℕ) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ),
      Conway.Shared.convexCanonicalNormalChart N d q v J K P := by
  classical
  obtain ⟨r, rows, hr, hrowsInj, hrows, hspan, hLI⟩ := selectedOriginalRowBasis N d v J
  obtain ⟨pivot, hp, hCR⟩ := independentRowsHavePivot r d (fun i k => (v (rows i) k : ℝ)) hLI
  obtain ⟨q, free, hrq, hf, hdisj, hcover⟩ := complementFreeIndices r d pivot hp
  let C : Matrix (Fin r) (Fin r) ℚ := fun i j => v (rows i) (pivot j)
  let F : Matrix (Fin r) (Fin q) ℚ := fun i j => v (rows i) (free j)
  let A : Matrix (Fin r) (Fin d) ℚ := fun i k => v (rows i) k
  have hC : C.det ≠ 0 := by
    intro hz
    have hcast : (C.det : ℝ) = Matrix.det (fun i j => (v (rows i) (pivot j) : ℝ)) :=
      (Rat.castHom ℝ).map_det C
    apply hCR
    rw [← hcast, hz]
    norm_num
  let split : Fin r ⊕ Fin q → Fin d := Sum.elim pivot free
  have hsplit : Function.Bijective split := by
    constructor
    · rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (hp hij)
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, hij.symm⟩)
      · exact False.elim (Set.disjoint_left.mp hdisj ⟨j, hij.symm⟩ ⟨i, rfl⟩)
      · exact congrArg Sum.inr (hf hij)
    · intro k
      have hk : k ∈ Set.range pivot ∪ Set.range free := by rw [hcover]; trivial
      rcases hk with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  let e : Fin r ⊕ Fin q ≃ Fin d := Equiv.ofBijective split hsplit
  let K : Matrix (Fin d) (Fin q) ℚ := fun l k =>
    Sum.elim (fun i => -(C⁻¹ * F) i k) (fun j => if j = k then 1 else 0) (e.symm l)
  let P : Matrix (Fin d) (Fin d) ℚ := 1 - A.transpose * (A * A.transpose)⁻¹ * A
  have hkp (i : Fin r) (k : Fin q) : K (pivot i) k = -(C⁻¹ * F) i k := by
    change Sum.elim (fun i => -(C⁻¹ * F) i k) (fun j => if j = k then 1 else 0)
      (e.symm (pivot i)) = _
    have he : e (Sum.inl i) = pivot i := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  have hkf (i k : Fin q) : K (free i) k = if i = k then 1 else 0 := by
    change Sum.elim (fun i => -(C⁻¹ * F) i k) (fun j => if j = k then 1 else 0)
      (e.symm (free i)) = _
    have he : e (Sum.inr i) = free i := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  refine ⟨q, K, P, ?_⟩
  exact ⟨r, rows, pivot, free, hrq, hrowsInj, hrows, hspan, hp, hf,
    hdisj, hcover, hC, hkp, hkf, rfl⟩

#print axioms canonicalChartExists

end LemmaCanonicalExistence


namespace LemmaStageTotality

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

lemma enumerateActiveRows (N q : ℕ) (h : Fin N → Fin q → ℚ)
    (hnonzero : ∃ i, WithLp.toLp 2 (fun k => (h i k : ℝ)) ≠ (0 : EuclideanSpace ℝ (Fin q)))
    (hinterior : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
      ((fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))) ''
        {i | WithLp.toLp 2 (fun k => (h i k : ℝ)) ≠ (0 : EuclideanSpace ℝ (Fin q))}))) :
    ∃ (n : ℕ) (active : Fin n → Fin N), 0 < n ∧ Function.Injective active ∧
      (∀ i, (∃ j, active j = i) ↔ h i ≠ 0) ∧
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range (fun i k => (h (active i) k : ℝ)))) := by
  classical
  let he : Fin N → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
  have hz (i : Fin N) : he i = 0 ↔ h i = 0 := by
    constructor
    · intro hh
      funext k
      have hk := congrArg (fun y : EuclideanSpace ℝ (Fin q) => y k) hh
      change (h i k : ℝ) = 0 at hk
      exact_mod_cast hk
    · intro hh
      ext k
      change (h i k : ℝ) = 0
      exact_mod_cast congrFun hh k
  let I : Finset (Fin N) := Finset.univ.filter (fun i => h i ≠ 0)
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ := hnonzero
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => hi ((hz i).mpr hh)⟩⟩
  let e : Fin I.card ≃ ↥I := (Finset.equivFinOfCardEq (rfl : I.card = I.card)).symm
  let active : Fin I.card → Fin N := fun j => (e j).val
  have hinj : Function.Injective active := fun i j hij => e.injective (Subtype.ext hij)
  have hactive (i : Fin N) : (∃ j, active j = i) ↔ h i ≠ 0 := by
    constructor
    · rintro ⟨j, rfl⟩
      exact (Finset.mem_filter.mp (e j).property).2
    · intro hi
      let ii : ↥I := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      exact ⟨e.symm ii, congrArg Subtype.val (e.apply_symm_apply ii)⟩
  have hrange : Set.range (fun j => he (active j)) = he '' {i | he i ≠ 0} := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨active j, fun hh => (hactive _).mp ⟨j, rfl⟩ ((hz _).mp hh), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj⟩ := (hactive i).mpr (fun hh => hi ((hz i).mpr hh))
      exact ⟨j, congrArg he hj⟩
  refine ⟨I.card, active, Finset.card_pos.mpr hI, hinj, hactive, ?_⟩
  apply functionInteriorOfEuclidean
  change (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (Set.range (fun j => he (active j))))
  rw [hrange]
  exact hinterior

abbrev ObjectiveSpecification
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ)) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range (fun i k => (h i k : ℝ)))) →
    ∀ z : Fin q → ℝ, Conway.Shared.convexShiftedObjective n q h weights shift
      (fun k => (objectiveOracle n q precision h weights shift k : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z + 1 / (2 : ℝ) ^ precision

abbrev ProbabilitySpecification
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ)) : Prop :=
  ∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ) (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
    0 < n → (∀ i, 0 < weights i) →
    let terms : Fin n → ℝ := fun i => (weights i : ℝ) * Real.exp
      ((shift i : ℝ) + ∑ k, (h i k : ℝ) * (z k : ℝ))
    ∀ i, abs ((probabilityOracle n q precision h weights shift z i : ℝ) -
      terms i / ∑ j, terms j) ≤ 1 / (2 : ℝ) ^ precision

lemma everyStateHasStage
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hObj : ObjectiveSpecification objectiveOracle)
    (hEval : ProbabilitySpecification probabilityOracle)
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ)) :
    ∃ queries result, Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle state queries result := by
  classical
  rcases state with ⟨J, x⟩
  obtain ⟨q, K, P, chart⟩ := LemmaCanonicalExistence.canonicalChartExists N d v J
  by_cases hq : 0 < q
  · obtain ⟨hnonzero, hinterior⟩ := LemmaCanonicalActiveDomain.canonicalActiveDomain
      accuracy N d q v J K P chart hq hzero
    let hAll : Fin N → Fin q → ℚ := fun i k => ∑ l, v i l * K l k
    obtain ⟨n, active, hn, hinj, hactive, hdomain⟩ := enumerateActiveRows N q hAll hnonzero hinterior
    let h : Fin n → Fin q → ℚ := fun i k => hAll (active i) k
    let weights : Fin n → ℚ := fun i => lambda (active i)
    let shift : Fin n → ℚ := fun i => ∑ l, v (active i) l * x l
    let B : ℕ := 1000 * (S + 1) ^ 4
    let pStage : ℕ := p + S + 3
    let Fgrid : ℕ := 2 * pStage + 16 * B + 16 * S + 64
    let pOBJ : ℕ := 2 * pStage + 8 * B + 4 * S + 32
    let pEVAL : ℕ := 2 * B + S + 8
    let raw := objectiveOracle n q pOBJ h weights shift
    have hweights (i : Fin n) : 0 < weights i := hlambda (active i)
    have hraw := hObj n q pOBJ h weights shift hn hweights hdomain
    rcases bits with ⟨_, _, _, _, _, _, _, roundGrid, _⟩
    obtain ⟨numerator, hnumerator⟩ := roundGrid q Fgrid raw
    let rounded : Fin q → ℚ := fun k => (numerator k : ℚ) / (2 : ℚ) ^ Fgrid
    let approximate := probabilityOracle n q pEVAL h weights shift rounded
    have heval := hEval n q pEVAL h weights shift rounded hn hweights
    let H : Finset (Fin n) := Finset.univ.filter (fun i =>
      3 * (1 / (64 * (n : ℝ) * ((2 : ℝ) ^ B) ^ 2)) / 2 ≤ (approximate i : ℝ))
    let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
    let u : Fin d → ℚ := fun i => ∑ k, K i k * rounded k
    let queries : List (List Bool) := [
      Conway.Shared.convexBinaryCodec [n, q, pOBJ] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift),
      Conway.Shared.convexBinaryCodec [n, q, pEVAL] []
        ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
          List.ofFn weights ++ List.ofFn shift ++ List.ofFn rounded)]
    by_cases hfull : affineSpan ℝ (he '' (H : Set (Fin n))) = ⊤
    · refine ⟨queries, Sum.inr (fun i => x i + u i), q, K, P, chart, Or.inr ?_⟩
      refine ⟨hq, n, active, raw, rounded, numerator, approximate, hn, hinj, hactive,
        rfl, rfl, rfl, hraw, ?_, ?_, heval, Or.inl ⟨hfull, rfl⟩⟩
      · intro k; rfl
      · intro k; exact (hnumerator k).1
    · let nextJ := J ∪ H.image active
      obtain ⟨q', K', P', chart'⟩ := LemmaCanonicalExistence.canonicalChartExists N d v nextJ
      refine ⟨queries, Sum.inl (nextJ, fun i => x i + ∑ j, (P i j - P' i j) * u j),
        q, K, P, chart, Or.inr ?_⟩
      refine ⟨hq, n, active, raw, rounded, numerator, approximate, hn, hinj, hactive,
        rfl, rfl, rfl, hraw, ?_, ?_, heval, Or.inr ⟨hfull, q', K', P', chart', rfl⟩⟩
      · intro k; rfl
      · intro k; exact (hnumerator k).1
  · exact ⟨[], Sum.inr x, q, K, P, chart, Or.inl ⟨by omega, rfl, rfl⟩⟩

#print axioms functionInteriorOfEuclidean
#print axioms enumerateActiveRows
#print axioms everyStateHasStage

end LemmaStageTotality


theorem Conway.Proofs.convexRecursivePrefixInvariants :
    Conway.Targets.convexRecursiveAccuracyEstimates →
      Conway.Targets.convexOriginalInputBitBounds →
        Conway.Targets.convexRecursivePrefixInvariants := by
  intro accuracy bits
  intro N d S Q p a v lambda objectiveOracle probabilityOracle
    hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
  dsimp only
  intro T states queries hstart hsteps
  have hcore := LemmaReachedPrefix.reachedPrefixCore accuracy bits N d S p v lambda
    objectiveOracle probabilityOracle hS hN hlambda hzero T states queries hstart hsteps
  rcases hcore with ⟨hT, horthogonal, hdimension, hdrop, hdomain⟩
  refine ⟨hT, horthogonal, hdimension, hdrop, ?_, hdomain⟩
  intro i
  exact LemmaStageTotality.everyStateHasStage accuracy bits N d S p v lambda
    objectiveOracle probabilityOracle hObj hEval hlambda hzero (states i)

#print axioms Conway.Proofs.convexRecursivePrefixInvariants
