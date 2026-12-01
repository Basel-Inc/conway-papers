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


namespace LemmaCanonicalKernelNorm

lemma dimensionNormBound (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (M : ℝ) (hM : 0 ≤ M) (hy : ∀ i, abs (y i) ≤ M) : ‖y‖ ≤ (d : ℝ) * M := by
  have hs : ‖y‖ ^ 2 ≤ (d : ℝ) * M ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).2 (hy i)
      _ = _ := by simp
  by_cases hd : d = 0
  · simp only [hd, Nat.cast_zero, zero_mul] at hs ⊢
    nlinarith [norm_nonneg y]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
    have hp : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) * M ^ 2 := by positivity
    apply (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Nat.cast_nonneg d) hM)).mp
    nlinarith

lemma matrixBoundFromCoordinates (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ)
    (M Z : ℝ) (hM : 0 ≤ M) (hZ : 0 ≤ Z)
    (hK : ∀ i k, abs (K i k) ≤ M) (z : Fin q → ℝ) (hz : ∀ k, abs (z k) ≤ Z) :
    ‖WithLp.toLp 2 (K.mulVec z)‖ ≤ (d : ℝ) * (q : ℝ) * M * Z := by
  have hrow (i : Fin d) : abs (K.mulVec z i) ≤ (q : ℝ) * M * Z := by
    change abs (∑ k, K i k * z k) ≤ _
    calc
      _ ≤ ∑ k, abs (K i k * z k) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin q, M * Z := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hK i k) (hz k) (abs_nonneg _) hM
      _ = _ := by simp; ring
  have hh := dimensionNormBound d (WithLp.toLp 2 (K.mulVec z)) ((q : ℝ) * M * Z)
    (by positivity) hrow
  simpa only [mul_assoc] using hh

noncomputable def kernelMap (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ) :
    (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ({ toFun := fun z => WithLp.toLp 2 (K.mulVec z)
     map_add' := by
       intro z w
       ext i
       change (∑ k, K i k * (z k + w k)) = (∑ k, K i k * z k) + ∑ k, K i k * w k
       simp only [mul_add, Finset.sum_add_distrib]
     map_smul' := by
       intro c z
       ext i
       change (∑ k, K i k * (c * z k)) = c * ∑ k, K i k * z k
       simp_rw [mul_left_comm (K i _) c]
       rw [Finset.mul_sum] } : (Fin q → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toContinuousLinearMap

lemma kernelMapNormBound (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hK : ∀ i k, abs (K i k) ≤ M) :
    ‖kernelMap d q K‖ ≤ (d : ℝ) * (q : ℝ) * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖WithLp.toLp 2 (K.mulVec z)‖ ≤ (d : ℝ) * (q : ℝ) * M * ‖z‖
  apply matrixBoundFromCoordinates d q K M ‖z‖ hM (norm_nonneg z) hK z
  intro k
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm z k

lemma canonicalKernelEntryBound
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    ∀ i k, abs (K i k : ℝ) ≤ (2 : ℝ) ^ (4 * S ^ 2) := by
  classical
  obtain ⟨D, kernel, hD, hDb, hkernel, hkernelb⟩ := LemmaCanonicalChartHeights.canonicalKernelHeight
    bits N d q S Q a v J K P hS hd hQ hQb ha hv chart
  intro i k
  have hnumInt : |kernel i k| ≤ (2 ^ (4 * S ^ 2) : ℕ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hkernelb i k
  have hnum : abs (kernel i k : ℝ) ≤ (2 : ℝ) ^ (4 * S ^ 2) := by exact_mod_cast hnumInt
  have hDReal : (0 : ℝ) < D := by exact_mod_cast hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (Nat.succ_le_iff.mpr hD)
  have hEq : (K i k : ℝ) = (kernel i k : ℝ) / (D : ℝ) := by exact_mod_cast hkernel i k
  rw [hEq, abs_div, abs_of_pos hDReal]
  exact (div_le_self (abs_nonneg _) hD1).trans hnum

lemma canonicalKernelMapNorm
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    ‖kernelMap d q (fun i k => (K i k : ℝ))‖ ≤ (2 : ℝ) ^ (6 * S ^ 2) := by
  classical
  have hK := canonicalKernelEntryBound bits N d q S Q a v J K P hS hd hQ hQb ha hv chart
  have hq : q ≤ S := by
    rcases chart with ⟨r, rows, pivot, free, hrq, rest⟩
    omega
  have hdR : (d : ℝ) ≤ S := by exact_mod_cast hd
  have hqR : (q : ℝ) ≤ S := by exact_mod_cast hq
  have hSpow : (S : ℝ) ≤ (2 : ℝ) ^ S := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := S)))
  have hSsquare : (S : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * S ^ 2) := by
    calc
      _ ≤ ((2 : ℝ) ^ S) ^ 2 := (sq_le_sq₀ (Nat.cast_nonneg S) (by positivity)).mpr hSpow
      _ = (2 : ℝ) ^ (2 * S) := by rw [← pow_mul]; congr 1; omega
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith only [hS])
  calc
    _ ≤ (d : ℝ) * (q : ℝ) * (2 : ℝ) ^ (4 * S ^ 2) :=
      kernelMapNormBound d q _ _ (by positivity) hK
    _ ≤ (S : ℝ) ^ 2 * (2 : ℝ) ^ (4 * S ^ 2) := by gcongr; nlinarith [hdR, hqR]
    _ ≤ (2 : ℝ) ^ (2 * S ^ 2) * (2 : ℝ) ^ (4 * S ^ 2) := by gcongr
    _ = _ := by rw [← pow_add]; congr 1; ring

#print axioms kernelMapNormBound
#print axioms canonicalKernelEntryBound
#print axioms canonicalKernelMapNorm

end LemmaCanonicalKernelNorm


namespace LemmaCanonicalChildTransport

lemma canonicalChildColumnMoments (N d q q' : ℕ)
    (v : Fin N → Fin d → ℚ) (J J' : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v J' K' P')
    (hJJ' : J ⊆ J') (m : EuclideanSpace ℝ (Fin d))
    (hm : m ∈ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J).orthogonal) :
    ∀ k : Fin q', inner ℝ
      (LemmaCanonicalKernelNorm.kernelMap d q' (fun i l => (K' i l : ℝ)) (Pi.single k 1)) m = 0 := by
  classical
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let V' := Conway.Shared.convexOriginalNormalSpace N d vReal J'
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d q' v J' K' P' chart'
  have hmono : V' ≤ V := LemmaChartCoordinates.originalNormalAntiMono N d vReal J J' hJJ'
  intro k
  have hcolumn : LemmaCanonicalKernelNorm.kernelMap d q' (fun i l => (K' i l : ℝ)) (Pi.single k 1) ∈ V' := by
    change WithLp.toLp 2 (fun i => ∑ l, (K' i l : ℝ) *
      (Pi.single k (1 : ℝ) : Fin q' → ℝ) l) ∈ (V' : Set _)
    rw [← hcoords.2]
    exact Set.mem_range_self (Pi.single k 1)
  exact Submodule.inner_right_of_mem_orthogonal (hmono hcolumn) hm

lemma canonicalProjectionFixesNormal (N d q : ℕ)
    (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J) :
    WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => y l)) = y := by
  classical
  let V := Conway.Shared.convexOriginalNormalSpace N d
    (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J
  let py := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => y l))
  have hp := LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q v J K P chart y
  have hh : inner ℝ (y - py) (y - py) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V.sub_mem hy hp.1) hp.2
  have hzero : y - py = 0 := inner_self_eq_zero.mp hh
  exact (sub_eq_zero.mp hzero).symm

lemma idealChildDecomposition (N d q q' : ℕ)
    (v : Fin N → Fin d → ℚ) (J J' : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v J' K' P')
    (x u : EuclideanSpace ℝ (Fin d))
    (hremainder : u - x ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J) :
    let delta := u - x
    let projected := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    let childProjected := WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    ∃ idealNormal : Fin q' → ℝ,
      u = (x + (projected - childProjected)) +
        LemmaCanonicalKernelNorm.kernelMap d q' (fun i l => (K' i l : ℝ)) idealNormal := by
  classical
  dsimp only
  let delta := u - x
  let projected := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
  let childProjected := WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
  have hfixed : projected = delta := canonicalProjectionFixesNormal N d q v J K P chart delta hremainder
  have hchild := (LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q'
    v J' K' P' chart' delta).1
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d q' v J' K' P' chart'
  have hRange : childProjected ∈ Set.range
      (fun z : Fin q' → ℝ => WithLp.toLp 2 (fun i => ∑ l, (K' i l : ℝ) * z l)) := by
    rw [hcoords.2]
    exact hchild
  obtain ⟨z, hz⟩ := hRange
  refine ⟨z, ?_⟩
  change u = (x + (projected - childProjected)) +
    WithLp.toLp 2 (fun i => ∑ l, (K' i l : ℝ) * z l)
  calc
    u = (x + (projected - childProjected)) + childProjected := by
      rw [hfixed]
      dsimp only [delta]
      abel
    _ = _ := congrArg (fun w => (x + (projected - childProjected)) + w) hz.symm

#print axioms canonicalChildColumnMoments
#print axioms canonicalProjectionFixesNormal
#print axioms idealChildDecomposition

end LemmaCanonicalChildTransport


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


end LemmaStageTotality


namespace LemmaCanonicalTransportBudget

lemma canonicalAffineInverseBound
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q n S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    let h : Fin n → Fin q → ℝ := fun i k => ((∑ l, v (active i) l * K l k : ℚ) : ℝ)
    let M : (Fin (q + 1) → Fin n) → Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
      fun ι i k => Fin.cases 1 (fun r => h (ι i) r) k
    ∀ ι, (M ι).det ≠ 0 → ∀ k, ∑ j, abs (((M ι)⁻¹) k j) ≤ (2 : ℝ) ^ (25 * S ^ 3) := by
  classical
  obtain ⟨E, hE, hEb, hfeature⟩ := LemmaCanonicalChartHeights.canonicalFeatureHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  choose feature hfeatureBound hfeatureEq using hfeature
  have hqS : q ≤ S := by
    rcases chart with ⟨r, rows, pivot, free, hrq, rest⟩
    omega
  have hcoordinates (i : Fin n) (k : Fin q) :
      ((∑ l, v (active i) l * K l k : ℚ) : ℝ) =
        (feature (active i) k : ℝ) / (E : ℝ) := by
    exact_mod_cast hfeatureEq (active i) k
  rcases bits with ⟨⟨_, _, affineHeight, _⟩, _⟩
  have hh := affineHeight S n q E (fun i k => feature (active i) k) hS hqS hE hEb
    (fun i k => hfeatureBound (active i) k)
  dsimp only
  simp_rw [hcoordinates]
  exact hh

lemma originalNodeNormBound (N d S Q : ℕ) (a : Fin N → Fin d → ℤ)
    (v : Fin N → Fin d → ℚ) (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) :
    ∀ i, ‖WithLp.toLp 2 (fun j => (v i j : ℝ))‖ ≤ (2 : ℝ) ^ (5 * S ^ 2) := by
  intro i
  have hQReal : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast (Nat.succ_le_iff.mpr hQ)
  have hcoord (j : Fin d) : abs (v i j : ℝ) ≤ (2 : ℝ) ^ (3 * S) := by
    have hhInt : |a i j| ≤ (2 ^ (3 * S) : ℕ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha i j
    have hh : abs (a i j : ℝ) ≤ (2 : ℝ) ^ (3 * S) := by exact_mod_cast hhInt
    have hEq : (v i j : ℝ) = (a i j : ℝ) / (Q : ℝ) := by exact_mod_cast hv i j
    rw [hEq, abs_div, abs_of_pos hQReal]
    exact (div_le_self (abs_nonneg _) hQ1).trans hh
  have hdR : (d : ℝ) ≤ S := by exact_mod_cast hd
  have hSpow : (S : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := S)))
  calc
    _ ≤ (d : ℝ) * (2 : ℝ) ^ (3 * S) :=
      LemmaCanonicalKernelNorm.dimensionNormBound d _ _ (by positivity) hcoord
    _ ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ (3 * S) := by gcongr; exact hdR.trans hSpow
    _ = (2 : ℝ) ^ (4 * S) := by rw [← pow_add]; congr 1; omega
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith only [hS])

lemma transportExponentBudget (S : ℕ) (hS : 2 ≤ S) :
    1 + (2 : ℝ) ^ (6 * S ^ 2) * (2 : ℝ) ^ (25 * S ^ 3) * (2 : ℝ) ^ (5 * S ^ 2) ≤
      (2 : ℝ) ^ (1000 * (S + 1) ^ 4) := by
  have h2 : S ^ 2 ≤ (S + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ S) 2).trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4))
  have h3 : S ^ 3 ≤ (S + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ S) 3).trans (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have hpos : 0 < (S + 1) ^ 4 := by positivity
  have hexponent : 25 * S ^ 3 + 11 * S ^ 2 + 1 ≤ 1000 * (S + 1) ^ 4 := by omega
  have hpow : 1 ≤ (2 : ℝ) ^ (25 * S ^ 3 + 11 * S ^ 2) := one_le_pow₀ (by norm_num)
  calc
    _ = 1 + (2 : ℝ) ^ (25 * S ^ 3 + 11 * S ^ 2) := by
      rw [← pow_add, ← pow_add]
      congr 2
      ring
    _ ≤ (2 : ℝ) ^ (25 * S ^ 3 + 11 * S ^ 2 + 1) := by
      rw [pow_succ (2 : ℝ) (25 * S ^ 3 + 11 * S ^ 2)]
      linarith
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hexponent

#print axioms canonicalAffineInverseBound
#print axioms originalNodeNormBound
#print axioms transportExponentBudget

end LemmaCanonicalTransportBudget

namespace LemmaCanonicalTransportBudget

lemma canonicalTransportFactorBound
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    1 + ‖LemmaCanonicalKernelNorm.kernelMap d q (fun i k => (K i k : ℝ))‖ *
      (2 : ℝ) ^ (25 * S ^ 3) * (2 : ℝ) ^ (5 * S ^ 2) ≤
        (2 : ℝ) ^ (1000 * (S + 1) ^ 4) := by
  have hnorm := LemmaCanonicalKernelNorm.canonicalKernelMapNorm bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  calc
    _ ≤ 1 + (2 : ℝ) ^ (6 * S ^ 2) * (2 : ℝ) ^ (25 * S ^ 3) * (2 : ℝ) ^ (5 * S ^ 2) := by gcongr
    _ ≤ _ := transportExponentBudget S hS

#print axioms canonicalTransportFactorBound

end LemmaCanonicalTransportBudget


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaAugmentedBasis

lemma augmentedRowsSpanTop (N q : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin q))
    (prob : Fin N → ℝ) (hsum : ∑ i, prob i = 1)
    (hmoment : ∑ i, prob i • h i = 0)
    (hspan : Submodule.span ℝ (Set.range h) = ⊤) :
    Submodule.span ℝ (Set.range (fun i : Fin N =>
      (Fin.cases (1 : ℝ) (fun k : Fin q => h i k) : Fin (q + 1) → ℝ))) = ⊤ := by
  classical
  let aug : Fin N → Fin (q + 1) → ℝ := fun i => Fin.cases 1 (fun k => h i k)
  let e0 : Fin (q + 1) → ℝ := Fin.cases 1 (fun _ => 0)
  let U := Submodule.span ℝ (Set.range aug)
  let embed : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] (Fin (q + 1) → ℝ) :=
    { toFun := fun z => Fin.cases 0 (fun k => z k)
      map_add' := by
        intro x y
        funext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp
      map_smul' := by
        intro c z
        funext k
        refine Fin.cases ?_ (fun j => ?_) k <;> simp }
  have hmomentCoordinate (k : Fin q) : ∑ i, prob i * h i k = 0 := by
    have hh := congrArg (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)) hmoment
    simp only [map_sum, map_smul, map_zero] at hh
    have hhK := congrFun hh k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hhK
    change (∑ i, prob i * h i k) = 0 at hhK
    exact hhK
  have he0Eq : (∑ i, prob i • aug i) = e0 := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [aug, e0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum
    · simpa [aug, e0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmomentCoordinate j
  have he0 : e0 ∈ U := by
    rw [← he0Eq]
    exact U.sum_mem (fun i _ => U.smul_mem (prob i) (Submodule.subset_span (Set.mem_range_self i)))
  have hEmbedRow (i : Fin N) : embed (h i) ∈ U := by
    have heq : embed (h i) = aug i - e0 := by
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp [embed, aug, e0]
    rw [heq]
    exact U.sub_mem (Submodule.subset_span (Set.mem_range_self i)) he0
  have hle : Submodule.span ℝ (Set.range h) ≤ U.comap embed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hEmbedRow i
  have hEmbedAll (z : EuclideanSpace ℝ (Fin q)) : embed z ∈ U := by
    apply hle
    rw [hspan]
    trivial
  apply top_unique
  intro w _
  have hdecomp : w = w 0 • e0 + embed (WithLp.toLp 2 (fun k => w k.succ)) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [embed, e0]
  rw [hdecomp]
  exact U.add_mem (U.smul_mem (w 0) he0) (hEmbedAll _)

lemma affineBasisExistsFromInterior
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N q : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin q))
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (Set.range h))) :
    ∃ ι : Fin (q + 1) → Fin N,
      Matrix.det ((fun i k : Fin (q + 1) => Fin.cases (1 : ℝ)
        (fun j : Fin q => h (ι i) j) k) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) ≠ 0 := by
  classical
  rcases accuracy with ⟨balanced, _⟩
  obtain ⟨prob, hpos, hsum, hmoment⟩ := balanced N q h hzero
  have hHullSpan : convexHull ℝ (Set.range h) ⊆
      (Submodule.span ℝ (Set.range h) : Set (EuclideanSpace ℝ (Fin q))) :=
    convexHull_min Submodule.subset_span (Submodule.convex _)
  have hspan : Submodule.span ℝ (Set.range h) = ⊤ :=
    (Submodule.span ℝ (Set.range h)).eq_top_of_nonempty_interior'
      ⟨0, interior_mono hHullSpan hzero⟩
  let aug : Fin N → Fin (q + 1) → ℝ := fun i => Fin.cases 1 (fun k => h i k)
  have haug : Submodule.span ℝ (Set.range aug) = ⊤ := augmentedRowsSpanTop N q h prob hsum hmoment hspan
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range aug)) = q + 1 := by rw [haug]; simp
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range aug)
  rw [hdim] at hex
  obtain ⟨f, hmem, hsp, hLI⟩ := hex
  choose ι hι using hmem
  let M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := fun i k => Fin.cases 1 (fun j => h (ι i) j) k
  have hRows : M.row = f := funext hι
  have hIndependent : LinearIndependent ℝ M.row := by rw [hRows]; exact hLI
  have hunit : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp hIndependent
  exact ⟨ι, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hunit)⟩

#print axioms augmentedRowsSpanTop
#print axioms affineBasisExistsFromInterior

end LemmaAugmentedBasis


set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaProjectedParentTransport

lemma idealEquationFromColumnMoments (N d q : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d))
    (K : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (h : Fin N → Fin q → ℝ) (ell : Fin N → ℝ)
    (parent ideal : EuclideanSpace ℝ (Fin d)) (idealNormal : Fin q → ℝ)
    (hcoord : ∀ i k, h i k = inner ℝ (v i) (K (Pi.single k 1)))
    (hdecomp : parent = ideal + K idealNormal)
    (hparent : ∀ k, inner ℝ (K (Pi.single k 1))
      (∑ i, Real.exp (ell i + inner ℝ (v i) parent) • v i) = 0) :
    ∀ k : Fin q, ∑ i, h i k * Real.exp
      (ell i + inner ℝ (v i) ideal + ∑ l, h i l * idealNormal l) = 0 := by
  classical
  have hK (z : Fin q → ℝ) : K z = ∑ l, z l • K (Pi.single l (1 : ℝ)) := by
    have hz : z = ∑ l, z l • Pi.single l (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      K z = K (∑ l, z l • Pi.single l (1 : ℝ)) := congrArg K hz
      _ = _ := by simp only [map_sum, map_smul]
  have hscore (i : Fin N) (z : Fin q → ℝ) :
      inner ℝ (v i) (K z) = ∑ l, h i l * z l := by
    rw [hK, inner_sum]
    simp_rw [inner_smul_right, ← hcoord]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hparentScore (i : Fin N) : ell i + inner ℝ (v i) parent =
      ell i + inner ℝ (v i) ideal + ∑ l, h i l * idealNormal l := by
    rw [hdecomp, inner_add_right, hscore]
    ring
  intro k
  have hp := hparent k
  simp only [inner_sum, inner_smul_right] at hp
  have hh (i : Fin N) : inner ℝ (K (Pi.single k 1)) (v i) = h i k :=
    (real_inner_comm _ _).trans (hcoord i k).symm
  simp_rw [hh, hparentScore] at hp
  simpa only [mul_comm] using hp

lemma projectedParentRootTransport
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (K : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (h : Fin N → Fin q → ℝ) (ell : Fin N → ℝ)
    (parent ideal computed : EuclideanSpace ℝ (Fin d))
    (idealNormal child : Fin q → ℝ) (A B : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hv : ∀ i, ‖v i‖ ≤ A)
    (hcoord : ∀ i k, h i k = inner ℝ (v i) (K (Pi.single k 1)))
    (hinterior : (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range h)))
    (hbasis : Conway.Shared.convexAffineBasisBound N q h B)
    (hdecomp : parent = ideal + K idealNormal)
    (hcolumns : ∀ k, K (Pi.single k 1) ∈ V)
    (hparent : (∑ i, Real.exp (ell i + inner ℝ (v i) parent) • v i) ∈ V.orthogonal)
    (hchild : ∀ k : Fin q, ∑ i, h i k * Real.exp
      (ell i + inner ℝ (v i) computed + ∑ l, h i l * child l) = 0) :
    ‖parent - (computed + K child)‖ ≤
      (1 + ‖K‖ * B * A) * ‖ideal - computed‖ := by
  classical
  rcases accuracy with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, transport, _⟩
  have hscalar (k : Fin q) : inner ℝ (K (Pi.single k 1))
      (∑ i, Real.exp (ell i + inner ℝ (v i) parent) • v i) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (hcolumns k) hparent
  have hideal := idealEquationFromColumnMoments N d q v K h ell parent ideal idealNormal hcoord hdecomp hscalar
  rcases hbasis with ⟨hbase, hbound⟩
  have hh := transport N d q h K v ell ideal computed idealNormal child A B
    hA hB hinterior hbase hbound hv hideal hchild
  rw [← hdecomp] at hh
  exact hh

#print axioms idealEquationFromColumnMoments
#print axioms projectedParentRootTransport

end LemmaProjectedParentTransport


namespace LemmaCanonicalRootTransport

lemma canonicalFullAffineBasisBound
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q n S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hinterior : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => ((∑ l, v (active i) l * K l k : ℚ) : ℝ)))))) :
    Conway.Shared.convexAffineBasisBound n q
      (fun i k => ((∑ l, v (active i) l * K l k : ℚ) : ℝ)) ((2 : ℝ) ^ (25 * S ^ 3)) := by
  classical
  dsimp only [Conway.Shared.convexAffineBasisBound]
  constructor
  · exact LemmaAugmentedBasis.affineBasisExistsFromInterior accuracy n q _ hinterior
  · exact LemmaCanonicalTransportBudget.canonicalAffineInverseBound bits
      N d q n S Q a v J K P active hS hd hQ hQb ha hv chart

lemma canonicalProjectedRootTransport
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q q' S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J J' : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v J' K' P')
    (hJJ' : J ⊆ J') (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (ell : Fin N → ℝ) (x parent computed child : EuclideanSpace ℝ (Fin d))
    (hparentRem : parent - x ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J)
    (hparentMoment : (∑ i, Real.exp (ell i + inner ℝ (WithLp.toLp 2 (fun l => (v i l : ℝ))) parent) •
      WithLp.toLp 2 (fun l => (v i l : ℝ))) ∈
        (Conway.Shared.convexOriginalNormalSpace N d
          (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J).orthogonal)
    (hchildRem : child - computed ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J')
    (hchildMoment : (∑ i, Real.exp (ell i + inner ℝ (WithLp.toLp 2 (fun l => (v i l : ℝ))) child) •
      WithLp.toLp 2 (fun l => (v i l : ℝ))) ∈
        (Conway.Shared.convexOriginalNormalSpace N d
          (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J').orthogonal) :
    let delta := parent - x
    let ideal := x + (WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l)) -
      WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l)))
    ‖parent - child‖ ≤ (2 : ℝ) ^ (1000 * (S + 1) ^ 4) * ‖ideal - computed‖ := by
  classical
  dsimp only
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let L := LemmaCanonicalKernelNorm.kernelMap d q' (fun i k => (K' i k : ℝ))
  let h : Fin N → Fin q' → ℝ := fun i k => ((∑ l, v i l * K' l k : ℚ) : ℝ)
  let ideal := x + (WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => (parent - x) l)) -
      WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => (parent - x) l)))
  obtain ⟨idealNormal, hParentDecomp⟩ := LemmaCanonicalChildTransport.idealChildDecomposition
    N d q q' v J J' K P K' P' chart chart' x parent hparentRem
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d q' v J' K' P' chart'
  have hRange : child - computed ∈ Set.range
      (fun z : Fin q' → ℝ => WithLp.toLp 2 (fun i => ∑ l, (K' i l : ℝ) * z l)) := by
    rw [hcoords.2]
    exact hchildRem
  obtain ⟨childNormal, hChildCoordinate⟩ := hRange
  have hChildDecomp : child = computed + L childNormal := by
    calc
      child = computed + (child - computed) := by abel
      _ = _ := congrArg (fun w => computed + w) hChildCoordinate.symm
  have hLcolumn (k : Fin q') (l : Fin d) : L (Pi.single k 1) l = (K' l k : ℝ) := by
    change (∑ j, (K' l j : ℝ) * (Pi.single k (1 : ℝ) : Fin q' → ℝ) j) = _
    simp [Pi.single_apply]
  have hcoord (i : Fin N) (k : Fin q') : h i k = inner ℝ (vReal i) (L (Pi.single k 1)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    simp_rw [hLcolumn]
    change ((∑ l, v i l * K' l k : ℚ) : ℝ) = ∑ l, (K' l k : ℝ) * (v i l : ℝ)
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hParentScalars := LemmaCanonicalChildTransport.canonicalChildColumnMoments
    N d q q' v J J' K P K' P' chart chart' hJJ' _ hparentMoment
  have hChildScalars := LemmaCanonicalChildTransport.canonicalChildColumnMoments
    N d q' q' v J' J' K' P' K' P' chart' chart' (fun _ hi => hi) _ hchildMoment
  have hideal := LemmaProjectedParentTransport.idealEquationFromColumnMoments N d q'
    vReal L h ell parent ideal idealNormal hcoord hParentDecomp hParentScalars
  have hchild := LemmaProjectedParentTransport.idealEquationFromColumnMoments N d q'
    vReal L h ell child computed childNormal hcoord hChildDecomp hChildScalars
  have hDomainE := LemmaCanonicalActiveDomain.canonicalProjectedInterior N d q' v J' K' P' chart' hzero
  have hDomain := LemmaStageTotality.functionInteriorOfEuclidean N q' h hDomainE
  have hBasis := canonicalFullAffineBasisBound accuracy bits N d q' N S Q a v J' K' P' id
    hS hd hQ hQb ha hv chart' hDomainE
  have hNodes := LemmaCanonicalTransportBudget.originalNodeNormBound N d S Q a v hS hd hQ ha hv
  rcases accuracy with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, transport, _⟩
  rcases hBasis with ⟨hBase, hInverse⟩
  have hdist := transport N d q' h L vReal ell ideal computed idealNormal childNormal
    ((2 : ℝ) ^ (5 * S ^ 2)) ((2 : ℝ) ^ (25 * S ^ 3))
    (by positivity) (by positivity) hDomain hBase hInverse hNodes hideal hchild
  rw [← hParentDecomp, ← hChildDecomp] at hdist
  have hFactor := LemmaCanonicalTransportBudget.canonicalTransportFactorBound bits
    N d q' S Q a v J' K' P' hS hd hQ hQb ha hv chart'
  exact hdist.trans (mul_le_mul_of_nonneg_right hFactor (norm_nonneg _))

#print axioms canonicalFullAffineBasisBound
#print axioms canonicalProjectedRootTransport

end LemmaCanonicalRootTransport


namespace LemmaCanonicalTangentGeometry

lemma tangentDifferenceSpaceAndMeasurements (N d q q' : ℕ)
    (v : Fin N → Fin d → ℚ) (J J' : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v J' K' P')
    (hJJ' : J ⊆ J') (delta : EuclideanSpace ℝ (Fin d))
    (hdelta : delta ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J) :
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
    let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
    let V' := Conway.Shared.convexOriginalNormalSpace N d vReal J'
    let pd := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    let cd := WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    pd - cd ∈ V ∧ pd - cd ∈ V'.orthogonal ∧
      (∀ i ∈ J', ∀ j ∈ J', inner ℝ (vReal i - vReal j) (pd - cd) =
        inner ℝ (vReal i - vReal j) delta) := by
  classical
  dsimp only
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let V' := Conway.Shared.convexOriginalNormalSpace N d vReal J'
  let pd := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
  let cd := WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
  have hfixed : pd = delta := LemmaCanonicalChildTransport.canonicalProjectionFixesNormal
    N d q v J K P chart delta hdelta
  have hpd := (LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q v J K P chart delta).1
  have hcd := (LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q' v J' K' P' chart' delta).1
  have hmono : V' ≤ V := LemmaChartCoordinates.originalNormalAntiMono N d vReal J J' hJJ'
  have hspace : pd - cd ∈ V := V.sub_mem hpd (hmono hcd)
  have horth : pd - cd ∈ V'.orthogonal := by
    have hh := LemmaCanonicalProjectorBridge.canonicalNestedIncrementOrthogonal
      N d q q' v J J' K P K' P' chart chart' hJJ'
      (0 : EuclideanSpace ℝ (Fin d)) delta V.orthogonal.zero_mem
    simpa only [zero_add] using hh
  refine ⟨hspace, horth, ?_⟩
  intro i hi j hj
  let W := Submodule.span ℝ (vReal '' (J' : Set (Fin N)))
  have hiW : vReal i ∈ W := Submodule.subset_span ⟨i, hi, rfl⟩
  have hjW : vReal j ∈ W := Submodule.subset_span ⟨j, hj, rfl⟩
  have hzero : inner ℝ (vReal i - vReal j) cd = 0 :=
    Submodule.inner_right_of_mem_orthogonal (W.sub_mem hiW hjW) hcd
  change inner ℝ (vReal i - vReal j) (pd - cd) = inner ℝ (vReal i - vReal j) delta
  rw [inner_sub_right, hfixed, hzero, sub_zero]

#print axioms tangentDifferenceSpaceAndMeasurements

end LemmaCanonicalTangentGeometry

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaProjectedHeavySpan

lemma normalMembershipSelected (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (J : Finset (Fin N)) (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ Conway.Shared.convexOriginalNormalSpace N d v J ↔ ∀ i, i ∈ J → inner ℝ (v i) z = 0 := by
  constructor
  · intro hz i hi
    have hrow : v i ∈ Submodule.span ℝ (v '' (J : Set (Fin N))) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hrow hz
  · intro hh
    have hle : Submodule.span ℝ (v '' (J : Set (Fin N))) ≤ (ℝ ∙ z).orthogonal := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hh i hi)
    apply (Submodule.mem_orthogonal _ z).mpr
    intro w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hw)

lemma projectedInnerEquality (d : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hproj : ∀ y, proj y ∈ V ∧ y - proj y ∈ V.orthogonal)
    (y z : EuclideanSpace ℝ (Fin d)) (hz : z ∈ V) : inner ℝ (proj y) z = inner ℝ y z := by
  have hh : inner ℝ (y - proj y) z = 0 :=
    (real_inner_comm _ _).trans (Submodule.inner_right_of_mem_orthogonal hz (hproj y).2)
  rw [inner_sub_left] at hh
  exact (sub_eq_zero.mp hh).symm

lemma normalUnionProjectedSpan (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (J H : Finset (Fin N))
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hproj : ∀ y, proj y ∈ Conway.Shared.convexOriginalNormalSpace N d v J ∧
      y - proj y ∈ (Conway.Shared.convexOriginalNormalSpace N d v J).orthogonal) :
    Conway.Shared.convexOriginalNormalSpace N d v (J ∪ H) =
      Conway.Shared.convexOriginalNormalSpace N d v J ⊓
        (Submodule.span ℝ ((fun i => proj (v i)) '' (H : Set (Fin N)))).orthogonal := by
  ext z
  constructor
  · intro hz
    have hall := (normalMembershipSelected N d v (J ∪ H) z).mp hz
    have hzV : z ∈ Conway.Shared.convexOriginalNormalSpace N d v J :=
      (normalMembershipSelected N d v J z).mpr (fun i hi => hall i (Finset.mem_union_left H hi))
    refine ⟨hzV, ?_⟩
    apply (normalMembershipSelected N d (fun i => proj (v i)) H z).mpr
    intro i hi
    rw [projectedInnerEquality d _ proj hproj (v i) z hzV]
    exact hall i (Finset.mem_union_right J hi)
  · rintro ⟨hzV, hzW⟩
    apply (normalMembershipSelected N d v (J ∪ H) z).mpr
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (normalMembershipSelected N d v J z).mp hzV i hi
    · have hh := (normalMembershipSelected N d (fun i => proj (v i)) H z).mp hzW i hi
      rw [projectedInnerEquality d _ proj hproj (v i) z hzV] at hh
      exact hh

lemma orthogonalDifferenceLiesInSpan (d : ℕ)
    (V W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hWV : W ≤ V)
    (t : EuclideanSpace ℝ (Fin d)) (htV : t ∈ V)
    (htOrth : t ∈ (V ⊓ W.orthogonal).orthogonal) : t ∈ W := by
  let w := W.starProjection t
  let u := t - w
  have hw : w ∈ W := W.starProjection_apply_mem t
  have huV : u ∈ V := V.sub_mem htV (hWV hw)
  have huW : u ∈ W.orthogonal := W.sub_starProjection_mem_orthogonal t
  have hu : u ∈ V ⊓ W.orthogonal := ⟨huV, huW⟩
  have hut : inner ℝ u t = 0 := Submodule.inner_right_of_mem_orthogonal hu htOrth
  have hwu : inner ℝ w u = 0 := Submodule.inner_right_of_mem_orthogonal hw huW
  have huw : inner ℝ u w = 0 := (real_inner_comm w u).trans hwu
  have hself : inner ℝ u u = 0 := by
    change inner ℝ u (t - w) = 0
    rw [inner_sub_right, hut, huw, sub_self]
  have hu0 : u = 0 := inner_self_eq_zero.mp hself
  have heq : t = w := sub_eq_zero.mp hu0
  exact heq.symm ▸ hw

lemma tangentInProjectedHeavySpan (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (J H : Finset (Fin N))
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hproj : ∀ y, proj y ∈ Conway.Shared.convexOriginalNormalSpace N d v J ∧
      y - proj y ∈ (Conway.Shared.convexOriginalNormalSpace N d v J).orthogonal)
    (t : EuclideanSpace ℝ (Fin d))
    (htV : t ∈ Conway.Shared.convexOriginalNormalSpace N d v J)
    (htChild : t ∈ (Conway.Shared.convexOriginalNormalSpace N d v (J ∪ H)).orthogonal) :
    t ∈ Submodule.span ℝ ((fun i => proj (v i)) '' (H : Set (Fin N))) := by
  let V := Conway.Shared.convexOriginalNormalSpace N d v J
  let W := Submodule.span ℝ ((fun i => proj (v i)) '' (H : Set (Fin N)))
  have hWV : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (hproj (v i)).1
  apply orthogonalDifferenceLiesInSpan d V W hWV t htV
  rw [normalUnionProjectedSpan N d v J H proj hproj] at htChild
  exact htChild

#print axioms normalUnionProjectedSpan
#print axioms orthogonalDifferenceLiesInSpan
#print axioms tangentInProjectedHeavySpan

end LemmaProjectedHeavySpan

namespace LemmaComputedStateRoot
lemma orthogonalRangeMatrixIff (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hrange : Set.range (fun z : Fin q → ℝ => WithLp.toLp 2 (K.mulVec z)) = (V : Set _))
    (m : EuclideanSpace ℝ (Fin d)) :
    m ∈ V.orthogonal ↔ ∀ k : Fin q, inner ℝ (WithLp.toLp 2 (fun l => K l k)) m = 0 := by
  classical
  constructor
  · intro hm k
    have hcolumn : WithLp.toLp 2 (fun l => K l k) ∈ V := by
      change WithLp.toLp 2 (fun l => K l k) ∈ (V : Set _)
      rw [← hrange]
      refine ⟨Pi.single k 1, ?_⟩
      ext l
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact Submodule.inner_right_of_mem_orthogonal hcolumn hm
  · intro hcolumns
    have htranspose : K.transpose.mulVec (fun l => m l) = 0 := by
      funext k
      have hh := hcolumns k
      simpa only [Matrix.mulVec, Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, star_trivial, Pi.zero_apply, mul_comm] using hh
    apply (Submodule.mem_orthogonal V m).mpr
    intro y hy
    have hyRange : y ∈ Set.range (fun z : Fin q → ℝ => WithLp.toLp 2 (K.mulVec z)) := by
      rw [hrange]
      exact hy
    obtain ⟨z, rfl⟩ := hyRange
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Pi.star_apply, star_trivial]
    change dotProduct (fun l => m l) (K.mulVec z) = 0
    calc
      _ = dotProduct z (K.transpose.mulVec (fun l => m l)) := by
        simpa only [Matrix.transpose_transpose] using
          Matrix.dotProduct_transpose_mulVec K.transpose (fun l => m l) z
      _ = 0 := by rw [htranspose]; simp


end LemmaComputedStateRoot


namespace LemmaProjectedHullTransfer

noncomputable def matrixLinear (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := by
  classical
  exact
    { toFun := fun x => WithLp.toLp 2 (A.mulVec (fun k => x k))
      map_add' := by
        intro x y
        ext i
        change (∑ k, A i k * (x k + y k)) = (∑ k, A i k * x k) + ∑ k, A i k * y k
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i
        change (∑ k, A i k * (c * x k)) = c * ∑ k, A i k * x k
        simp_rw [mul_left_comm (A i _) c]
        rw [Finset.mul_sum] }

lemma zeroHullTransfer (d q : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin q))
    (P : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (hker : ∀ y, L y = 0 → P y = 0) (s : Set (EuclideanSpace ℝ (Fin d)))
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ (L '' s)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (P '' s) := by
  rw [← L.image_convexHull] at hzero
  obtain ⟨y, hy, hLy⟩ := hzero
  rw [← P.image_convexHull]
  exact ⟨y, hy, hker y hLy⟩

lemma projectionKillsOrthogonal (d : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hproj : ∀ y, proj y ∈ V ∧ y - proj y ∈ V.orthogonal)
    (m : EuclideanSpace ℝ (Fin d)) (hm : m ∈ V.orthogonal) : proj m = 0 := by
  have hh := V.orthogonal.sub_mem hm (hproj m).2
  have heq : m - (m - proj m) = proj m := by abel
  rw [heq] at hh
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal (hproj m).1 hh)

lemma canonicalProjectedHullZero (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (J H : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ
      ((fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))) '' (H : Set (Fin N)))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ
      ((fun i => WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => (v i l : ℝ)))) ''
        (H : Set (Fin N))) := by
  classical
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let hReal : Fin N → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))
  let KR : Matrix (Fin d) (Fin q) ℝ := fun i k => (K i k : ℝ)
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let L := matrixLinear q d KR.transpose
  let B := matrixLinear d d (P.map (Rat.castHom ℝ))
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d q v J K P chart
  have hrange : Set.range (fun z : Fin q → ℝ => WithLp.toLp 2 (KR.mulVec z)) = (V : Set _) := hcoords.2
  have hproj (y : EuclideanSpace ℝ (Fin d)) : B y ∈ V ∧ y - B y ∈ V.orthogonal :=
    LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q v J K P chart y
  have hker (m : EuclideanSpace ℝ (Fin d)) (hLm : L m = 0) : B m = 0 := by
    have hraw : KR.transpose.mulVec (fun l => m l) = 0 := by
      have hh := congrArg WithLp.ofLp hLm
      change KR.transpose.mulVec (fun l => m l) = 0 at hh
      exact hh
    have hcolumns (k : Fin q) : inner ℝ (WithLp.toLp 2 (fun l => KR l k)) m = 0 := by
      have hh := congrFun hraw k
      simpa only [Matrix.mulVec, Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Pi.star_apply, star_trivial, Pi.zero_apply, mul_comm] using hh
    have hm := (LemmaComputedStateRoot.orthogonalRangeMatrixIff d q KR V hrange m).mpr hcolumns
    exact projectionKillsOrthogonal d V B hproj m hm
  have hfeature (i : Fin N) : L (vReal i) = hReal i := by
    ext k
    change (∑ l, (K l k : ℝ) * (v i l : ℝ)) = ((∑ l, v i l * K l k : ℚ) : ℝ)
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hImage : L '' (vReal '' (H : Set (Fin N))) = hReal '' (H : Set (Fin N)) := by
    ext w
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, (hfeature i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨vReal i, ⟨i, hi, rfl⟩, hfeature i⟩
  have hInput : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ (L '' (vReal '' (H : Set (Fin N)))) := by
    rw [hImage]
    exact hzero
  have hOutput := zeroHullTransfer d q L B hker (vReal '' (H : Set (Fin N))) hInput
  change (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ ((fun i => B (vReal i)) '' (H : Set (Fin N)))
  simpa only [Set.image_image, Function.comp_def] using hOutput

lemma canonicalTangentInProjectedDifferences
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q q' : ℕ) (v : Fin N → Fin d → ℚ) (J H : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v (J ∪ H) K' P')
    (delta : EuclideanSpace ℝ (Fin d))
    (hdelta : delta ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J)
    (i0 : Fin N) (hi0 : i0 ∈ H)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ
      ((fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))) '' (H : Set (Fin N)))) :
    let g : Fin N → EuclideanSpace ℝ (Fin d) := fun i =>
      WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => (v i l : ℝ)))
    let t := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l)) -
      WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    t ∈ Submodule.span ℝ ((fun i => g i - g i0) '' (H : Set (Fin N))) := by
  classical
  dsimp only
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let proj := matrixLinear d d (P.map (Rat.castHom ℝ))
  let g : Fin N → EuclideanSpace ℝ (Fin d) := fun i => proj (vReal i)
  let t := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l)) -
    WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
  have hproj (y : EuclideanSpace ℝ (Fin d)) :
      proj y ∈ Conway.Shared.convexOriginalNormalSpace N d vReal J ∧
        y - proj y ∈ (Conway.Shared.convexOriginalNormalSpace N d vReal J).orthogonal :=
    LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q v J K P chart y
  have ht := LemmaCanonicalTangentGeometry.tangentDifferenceSpaceAndMeasurements N d q q' v J (J ∪ H)
    K P K' P' chart chart' Finset.subset_union_left delta hdelta
  have hspan := LemmaProjectedHeavySpan.tangentInProjectedHeavySpan N d vReal J H proj hproj t ht.1 ht.2.1
  have hHull := canonicalProjectedHullZero N d q v J H K P chart hzero
  have hAff : (0 : EuclideanSpace ℝ (Fin d)) ∈ affineSpan ℝ (g '' (H : Set (Fin N))) := by
    apply convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
    exact hHull
  rcases accuracy with ⟨_, _, _, _, _, _, _, directions, _⟩
  have hDifferences := directions N d g H i0 hi0 hAff
  rw [hDifferences] at hspan
  exact hspan

#print axioms zeroHullTransfer
#print axioms canonicalProjectedHullZero
#print axioms canonicalTangentInProjectedDifferences

end LemmaProjectedHullTransfer


namespace LemmaActualProjectorHeight

lemma scaledRowGram (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℚ) (c : ℚ) :
    (c • A) * (c • A).transpose = (c * c) • (A * A.transpose) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma normalProjectorScaleInvariant (r d : ℕ) (A : Matrix (Fin r) (Fin d) ℚ)
    (c : ℚ) (hc : c ≠ 0) (hGram : (A * A.transpose).det ≠ 0) :
    (1 - (c • A).transpose * ((c • A) * (c • A).transpose)⁻¹ * (c • A) : Matrix (Fin d) (Fin d) ℚ) =
      1 - A.transpose * (A * A.transpose)⁻¹ * A := by
  have hproduct : (c • A).transpose * ((c • A) * (c • A).transpose)⁻¹ * (c • A) =
      A.transpose * (((c * c) • (A * A.transpose))⁻¹ * ((c * c) • A)) := by
    rw [scaledRowGram, Matrix.transpose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  rw [hproduct, LemmaCanonicalChartHeights.commonScaleInverseProduct r d (A * A.transpose) A
    (c * c) (mul_ne_zero hc hc) hGram]
  simp only [Matrix.mul_assoc]

lemma canonicalProjectorHeight
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (8 * S ^ 2) ∧
      ∀ i j, ∃ n : ℤ, P i j = (n : ℚ) / (D : ℚ) ∧ abs (P i j) ≤ 1 := by
  classical
  rcases bits with ⟨⟨_, _, _, projectorHeight, _⟩, _⟩
  rcases chart with ⟨r, rows, pivot, free, hrq, hrowsInj, hrows, hspan,
    hp, hf, hdisj, hcover, hC, hkp, hkf, hP⟩
  let A : Matrix (Fin r) (Fin d) ℤ := fun i k => a (rows i) k
  let Aq : Matrix (Fin r) (Fin d) ℚ := fun i k => (A i k : ℚ)
  let Av : Matrix (Fin r) (Fin d) ℚ := fun i k => v (rows i) k
  let Ar : Matrix (Fin r) (Fin d) ℝ := fun i k => (Av i k : ℝ)
  let C : Matrix (Fin r) (Fin r) ℚ := fun i j => Av i (pivot j)
  have hCR : Matrix.det (fun i j => Ar i (pivot j)) ≠ 0 := by
    have hh : (C.det : ℝ) = Matrix.det (fun i j => Ar i (pivot j)) := (Rat.castHom ℝ).map_det C
    rw [← hh]
    exact_mod_cast hC
  have hGR : (Ar * Ar.transpose).det ≠ 0 := LemmaNormalProjector.pivotRowGramNonsingular r d Ar pivot hCR
  have hGramCast : (Av * Av.transpose).map (Rat.castHom ℝ) = Ar * Ar.transpose := by
    ext i j
    change ((∑ k, Av i k * Av j k : ℚ) : ℝ) = ∑ k, (Av i k : ℝ) * (Av j k : ℝ)
    push_cast
    rfl
  have hGv : (Av * Av.transpose).det ≠ 0 := by
    intro hz
    have hh : (((Av * Av.transpose).det : ℚ) : ℝ) = (Ar * Ar.transpose).det := by
      calc
        _ = ((Av * Av.transpose).map (Rat.castHom ℝ)).det := (Rat.castHom ℝ).map_det _
        _ = _ := congrArg Matrix.det hGramCast
    apply hGR
    rw [← hh, hz]
    norm_num
  let c : ℚ := 1 / (Q : ℚ)
  have hc : c ≠ 0 := by dsimp only [c]; positivity
  have hAv : Av = c • Aq := by
    ext i k
    change v (rows i) k = c * (a (rows i) k : ℚ)
    rw [hv]
    dsimp only [c]
    ring
  have hGq : (Aq * Aq.transpose).det ≠ 0 := by
    intro hz
    apply hGv
    rw [hAv, scaledRowGram, Matrix.det_smul, hz, mul_zero]
  have hPq : P = 1 - Aq.transpose * (Aq * Aq.transpose)⁻¹ * Aq := by
    change P = 1 - Av.transpose * (Av * Av.transpose)⁻¹ * Av at hP
    rw [hAv] at hP
    exact hP.trans (normalProjectorScaleInvariant r d Aq c hc hGq)
  obtain ⟨D, hD, hDb, hentries⟩ := projectorHeight S r d A hS (by omega) hd
    (fun i k => ha (rows i) k) hGq
  refine ⟨D, hD, hDb, ?_⟩
  intro i j
  obtain ⟨n, hn, habs⟩ := hentries i j
  exact ⟨n, by rw [hPq]; exact hn, by rw [hPq]; exact habs⟩

lemma canonicalProjectedDifferenceHeight
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) (i0 : Fin N) :
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (9 * S ^ 2) ∧
      ∀ i j, ∃ n : ℤ, n.natAbs ≤ 2 ^ (11 * S ^ 2) ∧
        (∑ k, P j k * (v i k - v i0 k)) = (n : ℚ) / (E : ℚ) := by
  classical
  obtain ⟨D, hD, hDb, hentries⟩ := canonicalProjectorHeight bits N d q S Q a v J K P hS hd hQ hQb ha hv chart
  rcases bits with ⟨⟨_, _, _, _, differenceHeight, _⟩, _⟩
  obtain ⟨E, hE, hEb, hdiff⟩ := differenceHeight S N d Q D a P i0 hS hd hQ hD hQb hDb ha hentries
  refine ⟨E, hE, hEb, ?_⟩
  intro i j
  obtain ⟨n, hnb, heq⟩ := hdiff i j
  refine ⟨n, hnb, ?_⟩
  simp_rw [hv]
  have hterm (k : Fin d) : (a i k : ℚ) / (Q : ℚ) - (a i0 k : ℚ) / (Q : ℚ) =
      ((a i k : ℚ) - (a i0 k : ℚ)) / (Q : ℚ) := by ring
  simp_rw [hterm]
  exact heq

#print axioms normalProjectorScaleInvariant
#print axioms canonicalProjectorHeight
#print axioms canonicalProjectedDifferenceHeight

end LemmaActualProjectorHeight


namespace LemmaActualTangentRecovery

lemma recoveryOnSelectedRows
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d S D : ℕ) (a : Fin N → Fin d → ℤ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (H : Finset (Fin N))
    (y : EuclideanSpace ℝ (Fin d)) (epsilon : ℝ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hD : 0 < D)
    (hDb : D ≤ 2 ^ (9 * S ^ 2))
    (ha : ∀ i k, (a i k).natAbs ≤ 2 ^ (11 * S ^ 2))
    (hw : ∀ i k, w i k = (a i k : ℝ) / (D : ℝ))
    (hy : y ∈ Submodule.span ℝ (w '' (H : Set (Fin N))))
    (he : 0 ≤ epsilon) (hmeasure : ∀ i ∈ H, abs (inner ℝ (w i) y) ≤ epsilon) :
    ‖y‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon := by
  classical
  let e : Fin H.card ≃ ↥H := (Finset.equivFinOfCardEq (rfl : H.card = H.card)).symm
  let active : Fin H.card → Fin N := fun j => (e j).val
  have hactive (j : Fin H.card) : active j ∈ H := (e j).property
  have hrange : Set.range (fun j => w (active j)) = w '' (H : Set (Fin N)) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨active j, hactive j, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨e.symm ⟨i, hi⟩, ?_⟩
      simp only [active, Equiv.apply_symm_apply]
  have hcard : H.card ≤ S := (Finset.card_le_univ H).trans (by simpa using hN)
  rcases bits with ⟨⟨_, _, _, _, _, recovery, _⟩, _⟩
  apply recovery S H.card d D (fun j k => a (active j) k) (fun j => w (active j))
    y epsilon hS hcard hd hD hDb (fun j k => ha (active j) k) (fun j k => hw (active j) k)
  · rw [hrange]
    exact hy
  · exact he
  · intro j
    exact hmeasure (active j) (hactive j)

lemma actualTangentRecovery
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q q' S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J H : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v (J ∪ H) K' P')
    (delta : EuclideanSpace ℝ (Fin d))
    (hdelta : delta ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J)
    (i0 : Fin N) (hi0 : i0 ∈ H)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ
      ((fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))) '' (H : Set (Fin N))))
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hmeasure : ∀ i ∈ H, abs (inner ℝ
      (WithLp.toLp 2 (fun l => (v i l : ℝ)) - WithLp.toLp 2 (fun l => (v i0 l : ℝ))) delta) ≤ epsilon) :
    let t := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l)) -
      WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    ‖t‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon := by
  classical
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let proj := LemmaProjectedHullTransfer.matrixLinear d d (P.map (Rat.castHom ℝ))
  let w : Fin N → EuclideanSpace ℝ (Fin d) := fun i => proj (vReal i) - proj (vReal i0)
  let t := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l)) -
    WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
  have hspan := LemmaProjectedHullTransfer.canonicalTangentInProjectedDifferences accuracy
    N d q q' v J H K P K' P' chart chart' delta hdelta i0 hi0 hzero
  have ht := LemmaCanonicalTangentGeometry.tangentDifferenceSpaceAndMeasurements N d q q' v J (J ∪ H)
    K P K' P' chart chart' Finset.subset_union_left delta hdelta
  have hproj (z : EuclideanSpace ℝ (Fin d)) : proj z ∈ V ∧ z - proj z ∈ V.orthogonal :=
    LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q v J K P chart z
  have hm (i : Fin N) (hi : i ∈ H) : abs (inner ℝ (w i) t) ≤ epsilon := by
    have hpair : inner ℝ (w i) t = inner ℝ (vReal i - vReal i0) t := by
      change inner ℝ (proj (vReal i) - proj (vReal i0)) t = _
      rw [inner_sub_left, inner_sub_left,
        LemmaProjectedHeavySpan.projectedInnerEquality d V proj hproj (vReal i) t ht.1,
        LemmaProjectedHeavySpan.projectedInnerEquality d V proj hproj (vReal i0) t ht.1]
    rw [hpair, ht.2.2 i (Finset.mem_union_right J hi) i0 (Finset.mem_union_right J hi0)]
    exact hmeasure i hi
  obtain ⟨E, hE, hEb, hdiff⟩ := LemmaActualProjectorHeight.canonicalProjectedDifferenceHeight
    bits N d q S Q a v J K P hS hd hQ hQb ha hv chart i0
  choose num hnum hcoord using hdiff
  have hw (i : Fin N) (j : Fin d) : w i j = (num i j : ℝ) / (E : ℝ) := by
    have hh : ((∑ k, P j k * (v i k - v i0 k) : ℚ) : ℝ) = (num i j : ℝ) / (E : ℝ) := by
      exact_mod_cast hcoord i j
    calc
      w i j = ((∑ k, P j k * (v i k - v i0 k) : ℚ) : ℝ) := by
        change (∑ k, (P j k : ℝ) * (v i k : ℝ)) - (∑ k, (P j k : ℝ) * (v i0 k : ℝ)) = _
        push_cast
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := hh
  exact recoveryOnSelectedRows bits N d S E num w H t epsilon hS hN hd hE hEb hnum hw hspan he hm

#print axioms recoveryOnSelectedRows
#print axioms actualTangentRecovery

end LemmaActualTangentRecovery

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaCanonicalHeavyPairing

lemma transposePairing (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin q)) :
    inner ℝ y (WithLp.toLp 2 (K.mulVec (fun k => z k))) =
      inner ℝ (WithLp.toLp 2 (K.transpose.mulVec (fun l => y l))) z := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, star_trivial]
  change dotProduct (K.mulVec (fun k => z k)) (fun l => y l) =
    dotProduct (fun k => z k) (K.transpose.mulVec (fun l => y l))
  rw [dotProduct_comm]
  exact Matrix.dotProduct_transpose_mulVec K.transpose (fun l => y l) (fun k => z k)

lemma rationalFeaturePairing (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (i j : Fin N)
    (z : EuclideanSpace ℝ (Fin q)) :
    inner ℝ (WithLp.toLp 2 (fun l => (v i l : ℝ)) - WithLp.toLp 2 (fun l => (v j l : ℝ)))
      (WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec (fun k => z k))) =
    inner ℝ (WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ)) -
      WithLp.toLp 2 (fun k => ((∑ l, v j l * K l k : ℚ) : ℝ))) z := by
  rw [transposePairing]
  congr 1
  ext k
  change (∑ l, (K l k : ℝ) * ((v i l : ℝ) - (v j l : ℝ))) = _
  push_cast
  change (∑ l, (K l k : ℝ) * ((v i l : ℝ) - (v j l : ℝ))) =
    (∑ l, (v i l : ℝ) * (K l k : ℝ)) - (∑ l, (v j l : ℝ) * (K l k : ℝ))
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring

#print axioms transposePairing
#print axioms rationalFeaturePairing

end LemmaCanonicalHeavyPairing

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaSelectedHeavyData

lemma selectedImage (N n q : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin q))
    (active : Fin n → Fin N) (H : Finset (Fin n)) :
    h '' (H.image active : Set (Fin N)) = (fun j => h (active j)) '' (H : Set (Fin n)) := by
  ext y
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨active j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, rfl⟩

lemma selectedHeavyDataLift (N n q : ℕ) (h : Fin N → EuclideanSpace ℝ (Fin q))
    (active : Fin n → Fin N) (H : Finset (Fin n))
    (z : EuclideanSpace ℝ (Fin q)) (epsilon : ℝ)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ
      ((fun j => h (active j)) '' (H : Set (Fin n))))
    (hmeasure : ∀ i ∈ H, ∀ j ∈ H,
      abs (inner ℝ (h (active i) - h (active j)) z) ≤ epsilon) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ (h '' (H.image active : Set (Fin N))) ∧
      ∀ i ∈ H.image active, ∀ j ∈ H.image active,
        abs (inner ℝ (h i - h j) z) ≤ epsilon := by
  constructor
  · rw [selectedImage]
    exact hzero
  · intro i hi j hj
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    exact hmeasure a ha b hb

#print axioms selectedImage
#print axioms selectedHeavyDataLift

end LemmaSelectedHeavyData


namespace LemmaCanonicalHeavyTangent

lemma canonicalHeavyTangentBound
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q q' S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J H : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v (J ∪ H) K' P')
    (z : EuclideanSpace ℝ (Fin q)) (i0 : Fin N) (hi0 : i0 ∈ H)
    (hzero : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ
      ((fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))) '' (H : Set (Fin N))))
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hmeasure : ∀ i ∈ H, abs (inner ℝ
      (WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ)) -
       WithLp.toLp 2 (fun k => ((∑ l, v i0 l * K l k : ℚ) : ℝ))) z) ≤ epsilon) :
    let delta := WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec (fun k => z k))
    let t := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => delta l)) -
      WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => delta l))
    ‖t‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon := by
  classical
  let delta := WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec (fun k => z k))
  have hrange := (LemmaChartCoordinates.canonicalChartKernelRange N d q v J K P chart).2
  have hdelta : delta ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J := by
    change delta ∈ (Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J : Set _)
    rw [← hrange]
    exact ⟨fun k => z k, rfl⟩
  apply LemmaActualTangentRecovery.actualTangentRecovery accuracy bits N d q q' S Q a v
    J H K P K' P' hS hN hd hQ hQb ha hv chart chart' delta hdelta i0 hi0 hzero epsilon he
  intro i hi
  rw [LemmaCanonicalHeavyPairing.rationalFeaturePairing]
  exact hmeasure i hi

#print axioms canonicalHeavyTangentBound

end LemmaCanonicalHeavyTangent


namespace LemmaCanonicalContinuationError

lemma rationalContinuationStateCast (d q : ℕ)
    (P P' : Matrix (Fin d) (Fin d) ℚ) (K : Matrix (Fin d) (Fin q) ℚ)
    (x : Fin d → ℚ) (rounded : Fin q → ℚ) :
    WithLp.toLp 2 (fun i => ((x i + ∑ j, (P i j - P' i j) *
      (∑ k, K j k * rounded k) : ℚ) : ℝ)) =
    WithLp.toLp 2 (fun i => (x i : ℝ)) +
      (LemmaProjectedHullTransfer.matrixLinear d d (P.map (Rat.castHom ℝ)) -
       LemmaProjectedHullTransfer.matrixLinear d d (P'.map (Rat.castHom ℝ)))
        (LemmaProjectedHullTransfer.matrixLinear d q (K.map (Rat.castHom ℝ))
          (WithLp.toLp 2 (fun k => (rounded k : ℝ)))) := by
  ext i
  change ((x i + ∑ j, (P i j - P' i j) * (∑ k, K j k * rounded k) : ℚ) : ℝ) =
    (x i : ℝ) + ((∑ j, (P i j : ℝ) * (∑ k, (K j k : ℝ) * (rounded k : ℝ))) -
      (∑ j, (P' i j : ℝ) * (∑ k, (K j k : ℝ) * (rounded k : ℝ))))
  push_cast
  rw [← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma canonicalContinuationRootError
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q q' S Q : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (J H : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v (J ∪ H) K' P')
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (ell : Fin N → ℝ) (x parent computed child : EuclideanSpace ℝ (Fin d))
    (zstar z0 : EuclideanSpace ℝ (Fin q))
    (hdecomp : parent = x + WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec (fun k => zstar k)))
    (hcomputed : computed = x +
      (WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec
        ((K.map (Rat.castHom ℝ)).mulVec (fun k => z0 k))) -
       WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec
        ((K.map (Rat.castHom ℝ)).mulVec (fun k => z0 k)))))
    (hparentRem : parent - x ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J)
    (hparentMoment : (∑ i, Real.exp (ell i + inner ℝ (WithLp.toLp 2 (fun l => (v i l : ℝ))) parent) •
      WithLp.toLp 2 (fun l => (v i l : ℝ))) ∈
        (Conway.Shared.convexOriginalNormalSpace N d
          (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J).orthogonal)
    (hchildRem : child - computed ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) (J ∪ H))
    (hchildMoment : (∑ i, Real.exp (ell i + inner ℝ (WithLp.toLp 2 (fun l => (v i l : ℝ))) child) •
      WithLp.toLp 2 (fun l => (v i l : ℝ))) ∈
        (Conway.Shared.convexOriginalNormalSpace N d
          (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) (J ∪ H)).orthogonal)
    (i0 : Fin N) (hi0 : i0 ∈ H)
    (hHull : (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ
      ((fun i => WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))) '' (H : Set (Fin N))))
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hmeasure : ∀ i ∈ H, abs (inner ℝ
      (WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ)) -
       WithLp.toLp 2 (fun k => ((∑ l, v i0 l * K l k : ℚ) : ℝ))) (zstar - z0)) ≤ epsilon) :
    ‖parent - child‖ ≤ (2 : ℝ) ^ (1000 * (S + 1) ^ 4) *
      ((2 : ℝ) ^ (40 * S ^ 3) * epsilon) := by
  classical
  let L := LemmaProjectedHullTransfer.matrixLinear d q (K.map (Rat.castHom ℝ))
  let A := LemmaProjectedHullTransfer.matrixLinear d d (P.map (Rat.castHom ℝ))
  let A' := LemmaProjectedHullTransfer.matrixLinear d d (P'.map (Rat.castHom ℝ))
  let B := A - A'
  let ideal := x + B (parent - x)
  have htan := LemmaCanonicalHeavyTangent.canonicalHeavyTangentBound accuracy bits
    N d q q' S Q a v J H K P K' P' hS hN hd hQ hQb ha hv chart chart'
    (zstar - z0) i0 hi0 hHull epsilon he hmeasure
  change ‖B (L (zstar - z0))‖ ≤ (2 : ℝ) ^ (40 * S ^ 3) * epsilon at htan
  have hid : ideal - computed = B (L (zstar - z0)) := by
    have hp : parent - x = L zstar := by rw [hdecomp]; exact add_sub_cancel_left _ _
    have hc : computed = x + B (L z0) := hcomputed
    calc
      ideal - computed = B (parent - x) - B (L z0) := by rw [hc]; dsimp only [ideal]; abel
      _ = B ((parent - x) - L z0) := (map_sub B _ _).symm
      _ = B (L (zstar - z0)) := by rw [hp, map_sub L zstar z0]
  have hdist := LemmaCanonicalRootTransport.canonicalProjectedRootTransport accuracy bits
    N d q q' S Q a v J (J ∪ H) K P K' P' chart chart' Finset.subset_union_left
    hS hd hQ hQb ha hv hzero ell x parent computed child hparentRem hparentMoment hchildRem hchildMoment
  change ‖parent - child‖ ≤ (2 : ℝ) ^ (1000 * (S + 1) ^ 4) * ‖ideal - computed‖ at hdist
  rw [hid] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left htan (by positivity))

#print axioms canonicalContinuationRootError
#print axioms rationalContinuationStateCast

end LemmaCanonicalContinuationError


namespace LemmaComputedChartRoot

def WeightedRoot (N q : ℕ) (h : Fin N → Fin q → ℝ)
    (weight shift : Fin N → ℝ) (z : Fin q → ℝ) : Prop :=
  ∀ k, ∑ i, h i k * weight i * Real.exp (shift i + ∑ l, h i l * z l) = 0

lemma weightedRootExistsUnique
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N q : ℕ) (h : Fin N → Fin q → ℝ) (weight shift : Fin N → ℝ)
    (hweight : ∀ i, 0 < weight i)
    (hinterior : (0 : Fin q → ℝ) ∈ interior (convexHull ℝ (Set.range h))) :
    ∃! z, WeightedRoot N q h weight shift z := by
  classical
  rcases accuracy with ⟨_, birch, _⟩
  let ell : Fin N → ℝ := fun i => Real.log (weight i) + shift i
  have hexp (z : Fin q → ℝ) (i : Fin N) :
      Real.exp (ell i + ∑ l, h i l * z l) =
        weight i * Real.exp (shift i + ∑ l, h i l * z l) := by
    dsimp only [ell]
    rw [add_assoc, Real.exp_add, Real.exp_log (hweight i)]
  have hsame (z : Fin q → ℝ) : WeightedRoot N q h weight shift z ↔
      Conway.Shared.convexZeroMoment N q h ell z := by
    dsimp only [WeightedRoot, Conway.Shared.convexZeroMoment]
    simp_rw [hexp, mul_assoc]
  obtain ⟨z, hz, hunique⟩ := birch N q h hinterior ell
  exact ⟨z, (hsame z).mpr hz, fun z' hz' => hunique z' ((hsame z').mp hz')⟩

lemma canonicalChartRootExistsUnique
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ)))))) :
    let h : Fin N → Fin q → ℝ := fun i k => ((∑ l, v i l * K l k : ℚ) : ℝ)
    let shift : Fin N → ℝ := fun i => ((∑ l, v i l * x l : ℚ) : ℝ)
    ∃! z, WeightedRoot N q h (fun i => (lambda i : ℝ)) shift z := by
  classical
  dsimp only
  have hE := LemmaCanonicalActiveDomain.canonicalProjectedInterior N d q v J K P chart hzero
  have hF := LemmaStageTotality.functionInteriorOfEuclidean N q
    (fun i k => ((∑ l, v i l * K l k : ℚ) : ℝ)) hE
  apply weightedRootExistsUnique accuracy N q _ _ _ _ hF
  intro i
  exact_mod_cast hlambda i

lemma matrixScoreDecomposition (d q : ℕ) (K : Matrix (Fin d) (Fin q) ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) (z : Fin q → ℝ) :
    inner ℝ v (x + WithLp.toLp 2 (K.mulVec z)) =
      inner ℝ v x + ∑ k, (∑ l, v l * K l k) * z k := by
  rw [inner_add_right]
  congr 1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  change (∑ l, (∑ k, K l k * z k) * v l) = ∑ k, (∑ l, v l * K l k) * z k
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

lemma columnMomentEquation (N d q : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (weight : Fin N → ℝ)
    (K : Matrix (Fin d) (Fin q) ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : Fin q → ℝ) :
    let h : Fin N → Fin q → ℝ := fun i k => ∑ l, v i l * K l k
    let shift : Fin N → ℝ := fun i => inner ℝ (v i) x
    let u := x + WithLp.toLp 2 (K.mulVec z)
    let moment := ∑ i, (weight i * Real.exp (inner ℝ (v i) u)) • v i
    WeightedRoot N q h weight shift z ↔
      ∀ k : Fin q, inner ℝ (WithLp.toLp 2 (fun l => K l k)) moment = 0 := by
  classical
  dsimp only [WeightedRoot]
  have hcolumn (i : Fin N) (k : Fin q) :
      inner ℝ (WithLp.toLp 2 (fun l => K l k)) (v i) = ∑ l, v i l * K l k := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  simp_rw [inner_sum, inner_smul_right, hcolumn, matrixScoreDecomposition]
  simp only [mul_assoc, mul_comm, mul_left_comm]

#print axioms weightedRootExistsUnique
#print axioms canonicalChartRootExistsUnique
#print axioms matrixScoreDecomposition
#print axioms columnMomentEquation

end LemmaComputedChartRoot


namespace LemmaComputedStateRoot

noncomputable def Moment (N d : ℕ) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (weight : Fin N → ℝ) (u : EuclideanSpace ℝ (Fin d)) :=
  ∑ i, (weight i * Real.exp (inner ℝ (v i) u)) • v i


lemma canonicalWeightedRootIffNormalMoment (N d q : ℕ)
    (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ) (J : Finset (Fin N))
    (x : Fin d → ℚ) (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P) (z : Fin q → ℝ) :
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
    let xReal := WithLp.toLp 2 (fun l => (x l : ℝ))
    let KR : Matrix (Fin d) (Fin q) ℝ := fun l k => (K l k : ℝ)
    let h : Fin N → Fin q → ℝ := fun i k => ((∑ l, v i l * K l k : ℚ) : ℝ)
    let shift : Fin N → ℝ := fun i => ((∑ l, v i l * x l : ℚ) : ℝ)
    LemmaComputedChartRoot.WeightedRoot N q h (fun i => (lambda i : ℝ)) shift z ↔
      Moment N d vReal (fun i => (lambda i : ℝ)) (xReal + WithLp.toLp 2 (KR.mulVec z)) ∈
        (Conway.Shared.convexOriginalNormalSpace N d vReal J).orthogonal := by
  classical
  dsimp only
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let xReal := WithLp.toLp 2 (fun l => (x l : ℝ))
  let KR : Matrix (Fin d) (Fin q) ℝ := fun l k => (K l k : ℝ)
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d q v J K P chart
  have hrange : Set.range (fun z : Fin q → ℝ => WithLp.toLp 2 (KR.mulVec z)) = (V : Set _) := hcoords.2
  have hh (i : Fin N) (k : Fin q) : (∑ l, vReal i l * KR l k) = ((∑ l, v i l * K l k : ℚ) : ℝ) := by
    change (∑ l, (v i l : ℝ) * (K l k : ℝ)) = _
    push_cast
    rfl
  have hs (i : Fin N) : inner ℝ (vReal i) xReal = ((∑ l, v i l * x l : ℚ) : ℝ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    change (∑ l, (x l : ℝ) * (v i l : ℝ)) = _
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hmoment := LemmaComputedChartRoot.columnMomentEquation N d q vReal
    (fun i => (lambda i : ℝ)) KR xReal z
  dsimp only at hmoment
  simp_rw [hh, hs] at hmoment
  exact hmoment.trans (orthogonalRangeMatrixIff d q KR V hrange _).symm

lemma canonicalStateRootExistsUnique
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ)))))) :
    let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
    let xReal := WithLp.toLp 2 (fun l => (x l : ℝ))
    let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
    ∃! u : EuclideanSpace ℝ (Fin d),
      u - xReal ∈ V ∧ Moment N d vReal (fun i => (lambda i : ℝ)) u ∈ V.orthogonal := by
  classical
  dsimp only
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let xReal := WithLp.toLp 2 (fun l => (x l : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vReal J
  let KR : Matrix (Fin d) (Fin q) ℝ := fun l k => (K l k : ℝ)
  let L : (Fin q → ℝ) → EuclideanSpace ℝ (Fin d) := fun z => WithLp.toLp 2 (KR.mulVec z)
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d q v J K P chart
  have hrange : Set.range L = (V : Set _) := hcoords.2
  obtain ⟨z, hz, hunique⟩ := LemmaComputedChartRoot.canonicalChartRootExistsUnique
    accuracy N d q v lambda J x K P chart hlambda hzero
  have hsame (w : Fin q → ℝ) := canonicalWeightedRootIffNormalMoment N d q v lambda J x K P chart w
  have hmem (w : Fin q → ℝ) : L w ∈ V := by
    change L w ∈ (V : Set _)
    rw [← hrange]
    exact Set.mem_range_self w
  refine ⟨xReal + L z, ⟨?_, (hsame z).mp hz⟩, ?_⟩
  · change xReal + L z - xReal ∈ V
    simpa only [add_sub_cancel_left] using hmem z
  · intro u hu
    have hRange : u - xReal ∈ Set.range L := by rw [hrange]; exact hu.1
    obtain ⟨z', hz'⟩ := hRange
    have huEq : u = xReal + L z' := by rw [hz']; abel
    have hroot : LemmaComputedChartRoot.WeightedRoot N q
        (fun i k => ((∑ l, v i l * K l k : ℚ) : ℝ))
        (fun i => (lambda i : ℝ)) (fun i => ((∑ l, v i l * x l : ℚ) : ℝ)) z' := by
      apply (hsame z').mpr
      rw [← huEq]
      exact hu.2
    have heq : z' = z := hunique z' hroot
    rw [huEq, heq]

#print axioms orthogonalRangeMatrixIff
#print axioms canonicalWeightedRootIffNormalMoment
#print axioms canonicalStateRootExistsUnique

end LemmaComputedStateRoot


namespace LemmaComputedStateRoot

lemma zeroDimensionalChartRootExact (N d : ℕ) (v : Fin N → Fin d → ℚ)
    (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin 0) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d 0 v J K P)
    (u : EuclideanSpace ℝ (Fin d))
    (hremainder : u - WithLp.toLp 2 (fun l => (x l : ℝ)) ∈
      Conway.Shared.convexOriginalNormalSpace N d
        (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J) :
    u = WithLp.toLp 2 (fun l => (x l : ℝ)) := by
  classical
  have hcoords := LemmaChartCoordinates.canonicalChartKernelRange N d 0 v J K P chart
  have hRange : u - WithLp.toLp 2 (fun l => (x l : ℝ)) ∈
      Set.range (fun z : Fin 0 → ℝ => WithLp.toLp 2 (fun i => ∑ k, (K i k : ℝ) * z k)) := by
    rw [hcoords.2]
    exact hremainder
  obtain ⟨z, hz⟩ := hRange
  have hzero : WithLp.toLp 2 (fun i => ∑ k : Fin 0, (K i k : ℝ) * z k) =
      (0 : EuclideanSpace ℝ (Fin d)) := by
    ext i
    simp
  exact sub_eq_zero.mp (hz.symm.trans hzero)

lemma initialStateRootMatchesOriginal
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v ∅ K P)
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))))))
    (original computed : EuclideanSpace ℝ (Fin d))
    (horiginal : Moment N d (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ)))
      (fun i => (lambda i : ℝ)) original = 0)
    (hcomputed : Moment N d (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ)))
      (fun i => (lambda i : ℝ)) computed ∈
      (Conway.Shared.convexOriginalNormalSpace N d
        (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) ∅).orthogonal) :
    computed = original := by
  classical
  let vReal : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  have hV : Conway.Shared.convexOriginalNormalSpace N d vReal ∅ = ⊤ := by
    simp [Conway.Shared.convexOriginalNormalSpace]
  obtain ⟨u, hu, hunique⟩ := canonicalStateRootExistsUnique accuracy N d q v lambda ∅ 0 K P
    chart hlambda hzero
  have hOriginalRoot : original - WithLp.toLp 2 (fun l => ((0 : Fin d → ℚ) l : ℝ)) ∈
        Conway.Shared.convexOriginalNormalSpace N d vReal ∅ ∧
      Moment N d vReal (fun i => (lambda i : ℝ)) original ∈
        (Conway.Shared.convexOriginalNormalSpace N d vReal ∅).orthogonal := by
    constructor
    · rw [hV]; trivial
    · rw [horiginal]
      exact Submodule.zero_mem _
  have hComputedRoot : computed - WithLp.toLp 2 (fun l => ((0 : Fin d → ℚ) l : ℝ)) ∈
        Conway.Shared.convexOriginalNormalSpace N d vReal ∅ ∧
      Moment N d vReal (fun i => (lambda i : ℝ)) computed ∈
        (Conway.Shared.convexOriginalNormalSpace N d vReal ∅).orthogonal := by
    constructor
    · rw [hV]; trivial
    · exact hcomputed
  exact (hunique computed hComputedRoot).trans (hunique original hOriginalRoot).symm

#print axioms zeroDimensionalChartRootExact
#print axioms initialStateRootMatchesOriginal

end LemmaComputedStateRoot

namespace LemmaRationalHeavyAdapter

lemma exponentialScoreIdentity (n q : ℕ) (h : Fin n → Fin q → ℚ)
    (weight shift : Fin n → ℚ) (hweight : ∀ i, 0 < weight i)
    (z : EuclideanSpace ℝ (Fin q)) (i : Fin n) :
    Real.exp ((Real.log (weight i : ℝ) + (shift i : ℝ)) +
      inner ℝ (WithLp.toLp 2 (fun k => (h i k : ℝ))) z) =
      (weight i : ℝ) * Real.exp ((shift i : ℝ) + ∑ k, (h i k : ℝ) * z k) := by
  have hinner : inner ℝ (WithLp.toLp 2 (fun k => (h i k : ℝ))) z =
      ∑ k, (h i k : ℝ) * z k := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hinner, add_assoc, Real.exp_add, Real.exp_log (by exact_mod_cast hweight i)]

lemma rationalObjectiveIdentity (n q : ℕ) (h : Fin n → Fin q → ℚ)
    (weight shift : Fin n → ℚ) (hweight : ∀ i, 0 < weight i)
    (z : EuclideanSpace ℝ (Fin q)) :
    Conway.Shared.convexShiftedObjective n q h weight shift (fun k => z k) =
      Real.log (∑ i, Real.exp ((Real.log (weight i : ℝ) + (shift i : ℝ)) +
        inner ℝ (WithLp.toLp 2 (fun k => (h i k : ℝ))) z)) := by
  dsimp only [Conway.Shared.convexShiftedObjective]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact (exponentialScoreIdentity n q h weight shift hweight z i).symm

lemma rationalWeightedVectorMoment (n q : ℕ) (h : Fin n → Fin q → ℚ)
    (weight shift : Fin n → ℚ) (hweight : ∀ i, 0 < weight i)
    (z : EuclideanSpace ℝ (Fin q))
    (hroot : ∀ k, ∑ i, (h i k : ℝ) * (weight i : ℝ) *
      Real.exp ((shift i : ℝ) + ∑ l, (h i l : ℝ) * z l) = 0) :
    (∑ i, Real.exp ((Real.log (weight i : ℝ) + (shift i : ℝ)) +
      inner ℝ (WithLp.toLp 2 (fun k => (h i k : ℝ))) z) •
        WithLp.toLp 2 (fun k => (h i k : ℝ))) = (0 : EuclideanSpace ℝ (Fin q)) := by
  apply (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).injective
  simp only [map_sum, map_smul, map_zero]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  change (∑ i, Real.exp ((Real.log (weight i : ℝ) + (shift i : ℝ)) +
    inner ℝ (WithLp.toLp 2 (fun l => (h i l : ℝ))) z) * (h i k : ℝ)) = 0
  simp_rw [exponentialScoreIdentity n q h weight shift hweight]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hroot k

lemma rationalGridEuclideanBound (q F : ℕ) (raw rounded : Fin q → ℚ)
    (hround : ∀ k, abs (rounded k - raw k) ≤ 1 / (2 : ℚ) ^ F) :
    ‖WithLp.toLp 2 (fun k => (rounded k : ℝ)) - WithLp.toLp 2 (fun k => (raw k : ℝ))‖ ≤
      (q : ℝ) / (2 : ℝ) ^ F := by
  have hcoord (k : Fin q) : abs ((rounded k : ℝ) - (raw k : ℝ)) ≤ 1 / (2 : ℝ) ^ F := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (hround k)
    push_cast at hh
    exact hh
  have hh := LemmaCanonicalKernelNorm.dimensionNormBound q
    (WithLp.toLp 2 (fun k => (rounded k : ℝ)) - WithLp.toLp 2 (fun k => (raw k : ℝ)))
    (1 / (2 : ℝ) ^ F) (by positivity) hcoord
  simpa only [div_eq_mul_inv, one_mul] using hh

lemma heavyConclusionsFromRationalData
    (heavy : Conway.Targets.convexComputedHeavyStage)
    (n q S D p : ℕ) (a : Fin n → Fin q → ℤ) (h : Fin n → Fin q → ℚ)
    (weight shift : Fin n → ℚ) (raw rounded : Fin q → ℚ)
    (zstar : EuclideanSpace ℝ (Fin q)) (approximate : Fin n → ℚ)
    (hS : 2 ≤ S) (hn : 0 < n) (hnS : n ≤ S) (hq : 0 < q) (hqS : q ≤ S)
    (hD : 0 < D) (hDb : D ≤ 2 ^ (6 * S ^ 2))
    (ha : ∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2))
    (hcoordinates : ∀ i k, (h i k : ℝ) = (a i k : ℝ) / (D : ℝ))
    (hactive : ∀ i, WithLp.toLp 2 (fun k => (h i k : ℝ)) ≠ (0 : EuclideanSpace ℝ (Fin q)))
    (hweight : ∀ i, 0 < weight i) :
    let B : ℕ := 1000 * (S + 1) ^ 4
    let G : ℝ := (2 : ℝ) ^ B
    let e : ℝ := 1 / (2 : ℝ) ^ p
    let tau : ℝ := 1 / (64 * (n : ℝ) * G ^ 2)
    let nu : ℝ := e * tau / (64 * (q : ℝ) * G ^ 2)
    let F : ℕ := 2 * p + 16 * B + 16 * S + 64
    let pOBJ : ℕ := 2 * p + 8 * B + 4 * S + 32
    let pEVAL : ℕ := 2 * B + S + 8
    let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
    let z0 := WithLp.toLp 2 (fun k => (rounded k : ℝ))
    let H : Finset (Fin n) := Finset.univ.filter (fun i => 3 * tau / 2 ≤ (approximate i : ℝ))
    (∀ k, ∑ i, (h i k : ℝ) * (weight i : ℝ) *
      Real.exp ((shift i : ℝ) + ∑ l, (h i l : ℝ) * zstar l) = 0) →
    (∀ z : Fin q → ℝ, Conway.Shared.convexShiftedObjective n q h weight shift
      (fun k => (raw k : ℝ)) ≤ Conway.Shared.convexShiftedObjective n q h weight shift z +
        1 / (2 : ℝ) ^ pOBJ) →
    (∀ k, abs (rounded k - raw k) ≤ 1 / (2 : ℚ) ^ F) →
    (∀ i, abs ((approximate i : ℝ) - (weight i : ℝ) *
      Real.exp ((shift i : ℝ) + ∑ k, (h i k : ℝ) * (rounded k : ℝ)) /
        (∑ j, (weight j : ℝ) * Real.exp ((shift j : ℝ) + ∑ k, (h j k : ℝ) * (rounded k : ℝ)))) ≤
          1 / (2 : ℝ) ^ pEVAL) →
    H.Nonempty ∧ (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ (he '' (H : Set (Fin n))) ∧
      (∀ i ∈ H, ∀ j ∈ H, abs (inner ℝ (he i - he j) (z0 - zstar)) ≤ 4 * nu / tau) ∧
      ‖(Submodule.span ℝ (he '' (H : Set (Fin n)))).starProjection (z0 - zstar)‖ ≤
        4 * (2 : ℝ) ^ (40 * S ^ 3) * nu / tau := by
  classical
  dsimp only
  intro hroot hobjective hround hevaluation
  let ell : Fin n → ℝ := fun i => Real.log (weight i : ℝ) + (shift i : ℝ)
  let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
  let zr := WithLp.toLp 2 (fun k => (raw k : ℝ))
  let z0 := WithLp.toLp 2 (fun k => (rounded k : ℝ))
  have hVector := rationalWeightedVectorMoment n q h weight shift hweight zstar hroot
  have hgap : Real.log (∑ i, Real.exp (ell i + inner ℝ (he i) zr)) -
      Real.log (∑ i, Real.exp (ell i + inner ℝ (he i) zstar)) ≤
        1 / (2 : ℝ) ^ (2 * p + 8 * (1000 * (S + 1) ^ 4) + 4 * S + 32) := by
    have hh := hobjective (fun k => zstar k)
    change Conway.Shared.convexShiftedObjective n q h weight shift (fun k => zr k) ≤
      Conway.Shared.convexShiftedObjective n q h weight shift (fun k => zstar k) + _ at hh
    rw [rationalObjectiveIdentity n q h weight shift hweight zr,
      rationalObjectiveIdentity n q h weight shift hweight zstar] at hh
    linarith
  have hgrid := rationalGridEuclideanBound q (2 * p + 16 * (1000 * (S + 1) ^ 4) + 16 * S + 64)
    raw rounded hround
  have hEvalScore : ∀ i, abs ((approximate i : ℝ) -
      Real.exp (ell i + inner ℝ (he i) z0) / ∑ j, Real.exp (ell j + inner ℝ (he j) z0)) ≤
        1 / (2 : ℝ) ^ (2 * (1000 * (S + 1) ^ 4) + S + 8) := by
    intro i
    dsimp only [ell, he, z0]
    simp_rw [exponentialScoreIdentity n q h weight shift hweight]
    exact hevaluation i
  have hresult := heavy n q S D p a he ell raw rounded zstar approximate
    hS hn hnS hq hqS hD hDb ha hcoordinates hactive hVector hgap hgrid hEvalScore
  rcases hresult with ⟨_, hnonempty, _, _, hhull, hlog, htangent, _⟩
  exact ⟨hnonempty, hhull, hlog, htangent⟩

#print axioms exponentialScoreIdentity
#print axioms rationalObjectiveIdentity
#print axioms rationalWeightedVectorMoment
#print axioms rationalGridEuclideanBound
#print axioms heavyConclusionsFromRationalData

end LemmaRationalHeavyAdapter

namespace LemmaRationalHeavyAdapter

lemma weightedRootRestrictsToActive (N n q : ℕ) (h : Fin N → Fin q → ℚ)
    (weight shift : Fin N → ℚ) (active : Fin n → Fin N)
    (hinj : Function.Injective active)
    (hactive : ∀ i, (∃ j, active j = i) ↔ h i ≠ 0)
    (z : Fin q → ℝ)
    (hroot : ∀ k, ∑ i, (h i k : ℝ) * (weight i : ℝ) *
      Real.exp ((shift i : ℝ) + ∑ l, (h i l : ℝ) * z l) = 0) :
    ∀ k, ∑ j : Fin n, (h (active j) k : ℝ) * (weight (active j) : ℝ) *
      Real.exp ((shift (active j) : ℝ) + ∑ l, (h (active j) l : ℝ) * z l) = 0 := by
  classical
  intro k
  let f : Fin N → ℝ := fun i => (h i k : ℝ) * (weight i : ℝ) *
    Real.exp ((shift i : ℝ) + ∑ l, (h i l : ℝ) * z l)
  have hzero (i : Fin N) (hi : i ∉ Finset.univ.image active) : f i = 0 := by
    have hh : h i = 0 := by
      by_contra hn
      obtain ⟨j, hj⟩ := (hactive i).mpr hn
      exact hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
    dsimp only [f]
    have hk := congrFun hh k
    rw [hk]
    simp
  have hsum : (∑ j : Fin n, f (active j)) = ∑ i : Fin N, f i := by
    calc
      _ = ∑ i ∈ Finset.univ.image active, f i := (Finset.sum_image (fun _ _ _ _ hh => hinj hh)).symm
      _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i hi)
  exact hsum.trans (hroot k)

lemma logCoefficientMomentIdentity (N d : ℕ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (weight : Fin N → ℝ)
    (hweight : ∀ i, 0 < weight i) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ i, Real.exp (Real.log (weight i) + inner ℝ (v i) u) • v i) =
      ∑ i, (weight i * Real.exp (inner ℝ (v i) u)) • v i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.exp_add, Real.exp_log (hweight i)]

#print axioms weightedRootRestrictsToActive
#print axioms logCoefficientMomentIdentity

end LemmaRationalHeavyAdapter

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaFullRankTerminal

lemma fullAffineSpanGivesFullLinearSpan (n q : ℕ)
    (h : Fin n → EuclideanSpace ℝ (Fin q)) (H : Finset (Fin n))
    (hfull : affineSpan ℝ (h '' (H : Set (Fin n))) = ⊤) :
    Submodule.span ℝ (h '' (H : Set (Fin n))) = ⊤ := by
  have hnonempty : (interior (convexHull ℝ (h '' (H : Set (Fin n))))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hfull
  have hsub : convexHull ℝ (h '' (H : Set (Fin n))) ⊆
      (Submodule.span ℝ (h '' (H : Set (Fin n))) : Set (EuclideanSpace ℝ (Fin q))) :=
    convexHull_min Submodule.subset_span (Submodule.convex _)
  exact (Submodule.span ℝ (h '' (H : Set (Fin n)))).eq_top_of_nonempty_interior'
    (hnonempty.mono (interior_mono hsub))

lemma euclideanControlsCoordinateSupNorm (q : ℕ) (z : EuclideanSpace ℝ (Fin q)) :
    ‖(fun k => z k : Fin q → ℝ)‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro k
  have hs : (z k) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (z j)) (Finset.mem_univ k)
  rw [Real.norm_eq_abs]
  nlinarith [abs_nonneg (z k), norm_nonneg z, sq_abs (z k)]

lemma fullRankTerminalError (n d q : ℕ)
    (h : Fin n → EuclideanSpace ℝ (Fin q)) (H : Finset (Fin n))
    (K : (Fin q → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (rounded root : EuclideanSpace ℝ (Fin q)) (C : ℝ)
    (hfull : affineSpan ℝ (h '' (H : Set (Fin n))) = ⊤)
    (htangent : ‖(Submodule.span ℝ (h '' (H : Set (Fin n)))).starProjection (rounded - root)‖ ≤ C) :
    ‖(x + K (fun k => rounded k)) - (x + K (fun k => root k))‖ ≤ ‖K‖ * C := by
  have htop := fullAffineSpanGivesFullLinearSpan n q h H hfull
  have hdelta : ‖rounded - root‖ ≤ C := by simpa only [htop, Submodule.starProjection_top, ContinuousLinearMap.id_apply] using htangent
  let delta : Fin q → ℝ := fun k => rounded k - root k
  have heq : (x + K (fun k => rounded k)) - (x + K (fun k => root k)) = K delta := by
    change (x + K (fun k => rounded k)) - (x + K (fun k => root k)) =
      K ((fun k => rounded k) - (fun k => root k))
    rw [map_sub]
    abel
  have hsup : ‖delta‖ ≤ ‖rounded - root‖ := euclideanControlsCoordinateSupNorm q (rounded - root)
  rw [heq]
  exact (K.le_opNorm delta).trans
    (mul_le_mul_of_nonneg_left (hsup.trans hdelta) (norm_nonneg K))

#print axioms fullAffineSpanGivesFullLinearSpan
#print axioms euclideanControlsCoordinateSupNorm
#print axioms fullRankTerminalError

end LemmaFullRankTerminal

namespace LemmaRecursiveErrorBudget

lemma recoveryFitsGeometryBudget (S : ℕ) (hS : 2 ≤ S) :
    (2 : ℝ) ^ (40 * S ^ 3) ≤ (2 : ℝ) ^ (1000 * (S + 1) ^ 4) := by
  have h3 : S ^ 3 ≤ (S + 1) ^ 4 :=
    (Nat.pow_le_pow_left (Nat.le_succ S) 3).trans
      (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  apply pow_le_pow_right₀ (by norm_num)
  omega

lemma geometricStageError (q : ℕ) (hq : 0 < q) (G e tau K R : ℝ)
    (hG : 0 < G) (he : 0 ≤ e) (htau : 0 < tau)
    (hK0 : 0 ≤ K) (hK : K ≤ G) (hR0 : 0 ≤ R) (hR : R ≤ G) :
    K * (4 * R * (e * tau / (64 * (q : ℝ) * G ^ 2)) / tau) ≤ e / (16 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  calc
    _ ≤ G * (4 * G * (e * tau / (64 * (q : ℝ) * G ^ 2)) / tau) := by gcongr
    _ = _ := by field_simp; ring

lemma uniformStageErrorBudget (S d q p : ℕ) (hd : 0 < d) (hdS : d ≤ S) (hq : 0 < q) :
    (1 / (2 : ℝ) ^ (p + S + 3)) / (16 * (q : ℝ)) ≤
      (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdPower : (d : ℝ) ≤ (2 : ℝ) ^ S := by
    have hnat : d ≤ 2 ^ S := hdS.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := S)))
    exact_mod_cast hnat
  have hPower : (2 : ℝ) ^ (p + S + 3) = (2 : ℝ) ^ p * (2 : ℝ) ^ S * 8 := by
    rw [pow_add, pow_add]
    norm_num
  have hprod : (2 : ℝ) ^ p * (8 * (d : ℝ)) ≤ (2 : ℝ) ^ (p + S + 3) := by
    rw [hPower]
    calc
      _ ≤ (2 : ℝ) ^ p * (8 * (2 : ℝ) ^ S) := by gcongr
      _ = _ := by ring
  have hfactor : (1 : ℝ) ≤ 16 * (q : ℝ) := by
    have hh : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_iff.mpr hq)
    linarith
  calc
    _ ≤ 1 / (2 : ℝ) ^ (p + S + 3) := div_le_self (by positivity) hfactor
    _ ≤ 1 / ((2 : ℝ) ^ p * (8 * (d : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) hprod
    _ = _ := by ring

#print axioms recoveryFitsGeometryBudget
#print axioms geometricStageError
#print axioms uniformStageErrorBudget

end LemmaRecursiveErrorBudget


namespace LemmaActualStageAccuracy

def RootAt (N d : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (state : Finset (Fin N) × (Fin d → ℚ)) (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  let vr : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
  let V := Conway.Shared.convexOriginalNormalSpace N d vr state.1
  u - WithLp.toLp 2 (fun l => (state.2 l : ℝ)) ∈ V ∧
    LemmaComputedStateRoot.Moment N d vr (fun i => (lambda i : ℝ)) u ∈ V.orthogonal

lemma coordinateRootOfStateRoot (N d q : ℕ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ) (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (u : EuclideanSpace ℝ (Fin d)) (hu : RootAt N d v lambda (J,x) u) :
    ∃ z : EuclideanSpace ℝ (Fin q),
      u = WithLp.toLp 2 (fun l => (x l : ℝ)) +
        WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec (fun k => z k)) ∧
      ∀ k, ∑ i, ((∑ l, v i l * K l k : ℚ) : ℝ) * (lambda i : ℝ) *
        Real.exp (((∑ l, v i l * x l : ℚ) : ℝ) +
          ∑ j, ((∑ l, v i l * K l j : ℚ) : ℝ) * z j) = 0 := by
  classical
  have hrange := (LemmaChartCoordinates.canonicalChartKernelRange N d q v J K P chart).2
  have hmem : u - WithLp.toLp 2 (fun l => (x l : ℝ)) ∈ Set.range
      (fun z : Fin q → ℝ => WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec z)) := by
    change u - WithLp.toLp 2 (fun l => (x l : ℝ)) ∈ Set.range
      (fun z : Fin q → ℝ => WithLp.toLp 2 (fun i => ∑ k, (K i k : ℝ) * z k))
    rw [hrange]
    exact hu.1
  obtain ⟨z, hz⟩ := hmem
  have hdecomp : u = WithLp.toLp 2 (fun l => (x l : ℝ)) +
      WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec z) := by
    calc
      u = WithLp.toLp 2 (fun l => (x l : ℝ)) + (u - WithLp.toLp 2 (fun l => (x l : ℝ))) := by abel
      _ = _ := congrArg (fun w => WithLp.toLp 2 (fun l => (x l : ℝ)) + w) hz.symm
  refine ⟨WithLp.toLp 2 z, hdecomp, ?_⟩
  have hm := (LemmaComputedStateRoot.canonicalWeightedRootIffNormalMoment N d q v lambda J x K P chart z).mpr
    (by
      change LemmaComputedStateRoot.Moment N d (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ)))
        (fun i => (lambda i : ℝ)) (WithLp.toLp 2 (fun l => (x l : ℝ)) +
          WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec z)) ∈ _
      rw [← hdecomp]
      exact hu.2)
  exact hm

lemma actualPositiveStageHeavy
    (heavy : Conway.Targets.convexComputedHeavyStage)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (N d q n S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ) (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N) (raw rounded : Fin q → ℚ) (approximate : Fin n → ℚ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hq : 0 < q) (hn : 0 < n) (hinj : Function.Injective active)
    (hactive : ∀ i, (∃ j, active j = i) ↔ (fun k => ∑ l, v i l * K l k) ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) (hu : RootAt N d v lambda (J,x) u) :
    let B : ℕ := 1000 * (S + 1) ^ 4
    let G : ℝ := (2 : ℝ) ^ B
    let pStage := p + S + 3
    let tau : ℝ := 1 / (64 * (n : ℝ) * G ^ 2)
    let nu : ℝ := (1 / (2 : ℝ) ^ pStage) * tau / (64 * (q : ℝ) * G ^ 2)
    let h : Fin n → Fin q → ℚ := fun i k => ∑ l, v (active i) l * K l k
    let shift : Fin n → ℚ := fun i => ∑ l, v (active i) l * x l
    let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
    let H : Finset (Fin n) := Finset.univ.filter (fun i => 3 * tau / 2 ≤ (approximate i : ℝ))
    (∀ z : Fin q → ℝ, Conway.Shared.convexShiftedObjective n q h (fun i => lambda (active i)) shift
      (fun k => (raw k : ℝ)) ≤ Conway.Shared.convexShiftedObjective n q h (fun i => lambda (active i)) shift z +
        1 / (2 : ℝ) ^ (2 * pStage + 8 * B + 4 * S + 32)) →
    (∀ k, abs (rounded k - raw k) ≤ 1 / (2 : ℚ) ^ (2 * pStage + 16 * B + 16 * S + 64)) →
    (∀ i, abs ((approximate i : ℝ) - (lambda (active i) : ℝ) *
      Real.exp ((shift i : ℝ) + ∑ k, (h i k : ℝ) * (rounded k : ℝ)) /
        (∑ j, (lambda (active j) : ℝ) * Real.exp ((shift j : ℝ) + ∑ k, (h j k : ℝ) * (rounded k : ℝ)))) ≤
          1 / (2 : ℝ) ^ (2 * B + S + 8)) →
    ∃ zstar : EuclideanSpace ℝ (Fin q),
      u = WithLp.toLp 2 (fun l => (x l : ℝ)) + WithLp.toLp 2 ((K.map (Rat.castHom ℝ)).mulVec (fun k => zstar k)) ∧
      H.Nonempty ∧ (0 : EuclideanSpace ℝ (Fin q)) ∈ convexHull ℝ (he '' (H : Set (Fin n))) ∧
      (∀ i ∈ H, ∀ j ∈ H, abs (inner ℝ (he i - he j)
        (WithLp.toLp 2 (fun k => (rounded k : ℝ)) - zstar)) ≤ 4 * nu / tau) ∧
      ‖(Submodule.span ℝ (he '' (H : Set (Fin n)))).starProjection
        (WithLp.toLp 2 (fun k => (rounded k : ℝ)) - zstar)‖ ≤ 4 * (2 : ℝ) ^ (40 * S ^ 3) * nu / tau := by
  classical
  dsimp only
  intro hobjective hround heval
  obtain ⟨zstar, hdecomp, hroot⟩ := coordinateRootOfStateRoot N d q v lambda J x K P chart u hu
  obtain ⟨D, hD, hDb, hcoord⟩ := LemmaCanonicalChartHeights.canonicalFeatureHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  choose nums hnums heq using hcoord
  have hnS : n ≤ S := (by simpa using Fintype.card_le_of_injective active hinj : n ≤ N).trans hN
  have hqS : q ≤ S := by rcases chart with ⟨r, rows, pivot, free, hrq, rest⟩; omega
  have hnonzero (i : Fin n) : WithLp.toLp 2 (fun k => ((∑ l, v (active i) l * K l k : ℚ) : ℝ)) ≠
      (0 : EuclideanSpace ℝ (Fin q)) := by
    intro hz
    have hh := (hactive (active i)).mp ⟨i, rfl⟩
    apply hh
    funext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin q) => z k) hz
    change ((∑ l, v (active i) l * K l k : ℚ) : ℝ) = 0 at hk
    change (∑ l, v (active i) l * K l k : ℚ) = 0
    exact_mod_cast hk
  have hcoordinates (i : Fin n) (k : Fin q) : ((∑ l, v (active i) l * K l k : ℚ) : ℝ) =
      (nums (active i) k : ℝ) / (D : ℝ) := by exact_mod_cast heq (active i) k
  have hactiveRoot := LemmaRationalHeavyAdapter.weightedRootRestrictsToActive N n q
    (fun i k => ∑ l, v i l * K l k) lambda (fun i => ∑ l, v i l * x l) active hinj hactive
    (fun k => zstar k) hroot
  have hh := LemmaRationalHeavyAdapter.heavyConclusionsFromRationalData heavy
    n q S D (p + S + 3) (fun i k => nums (active i) k)
    (fun i k => ∑ l, v (active i) l * K l k) (fun i => lambda (active i))
    (fun i => ∑ l, v (active i) l * x l) raw rounded zstar approximate hS hn hnS hq hqS
    hD hDb (fun i k => hnums (active i) k) hcoordinates hnonzero (fun i => hlambda (active i))
    hactiveRoot hobjective hround heval
  exact ⟨zstar, hdecomp, hh⟩

#print axioms coordinateRootOfStateRoot
#print axioms actualPositiveStageHeavy

end LemmaActualStageAccuracy


namespace LemmaActualStageAccuracy

lemma actualStageError
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (heavy : Conway.Targets.convexComputedHeavyStage)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hdpos : 0 < d)
    (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (result : Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle state queries result)
    (u : EuclideanSpace ℝ (Fin d)) (hu : RootAt N d v lambda state u) :
    Sum.elim
      (fun next => ∀ child : EuclideanSpace ℝ (Fin d), RootAt N d v lambda next child →
        ‖u - child‖ ≤ (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ)))
      (fun terminal => ‖WithLp.toLp 2 (fun l => (terminal l : ℝ)) - u‖ ≤
        (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ))) result := by
  classical
  rcases state with ⟨J,x⟩
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q, K, P, chart, branch⟩
  rcases branch with ⟨hq, hqueries, hresult⟩ | ⟨hq, n, active, raw, rounded,
    numerator, approximate, hn, hinj, hactive, hraw, happroximate, hqueries,
    hobjective, hgrid, hround, hprobability, hbranch⟩
  · subst q
    rw [hresult]
    change ‖WithLp.toLp 2 (fun l => (x l : ℝ)) - u‖ ≤ (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ))
    have heq := LemmaComputedStateRoot.zeroDimensionalChartRootExact N d v J x K P chart u hu.1
    rw [heq, sub_self, norm_zero]
    positivity
  let B : ℕ := 1000 * (S + 1) ^ 4
  let G : ℝ := (2 : ℝ) ^ B
  let R : ℝ := (2 : ℝ) ^ (40 * S ^ 3)
  let tau : ℝ := 1 / (64 * (n : ℝ) * G ^ 2)
  let e : ℝ := 1 / (2 : ℝ) ^ (p + S + 3)
  let nu : ℝ := e * tau / (64 * (q : ℝ) * G ^ 2)
  let h : Fin n → Fin q → ℚ := fun i k => ∑ l, v (active i) l * K l k
  let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
  let H : Finset (Fin n) := Finset.univ.filter (fun i => 3 * tau / 2 ≤ (approximate i : ℝ))
  let z0 : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun k => (rounded k : ℝ))
  let xR : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun l => (x l : ℝ))
  let L := LemmaCanonicalKernelNorm.kernelMap d q (fun l k => (K l k : ℝ))
  have hG : 0 < G := by dsimp only [G]; positivity
  have htau : 0 < tau := by dsimp only [tau]; positivity
  have hnu : 0 ≤ nu := by dsimp only [nu, e]; positivity
  have hR : R ≤ G := LemmaRecursiveErrorBudget.recoveryFitsGeometryBudget S hS
  have hL : ‖L‖ ≤ G := by
    have hh := LemmaCanonicalKernelNorm.canonicalKernelMapNorm bits
      N d q S Q a v J K P hS hd hQ hQb ha hv chart
    have h23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
    exact hh.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 6 * S ^ 2 ≤ 40 * S ^ 3)).trans hR)
  obtain ⟨zstar, hdecomp, hH, hhull, hmeasure, htangent⟩ := actualPositiveStageHeavy heavy bits
    N d q n S Q p a v lambda J x K P active raw rounded approximate hS hN hd hQ hQb ha hv hlambda
    chart hq hn hinj hactive u hu hobjective hround hprobability
  rcases hbranch with ⟨hfull, hresult⟩ | ⟨hdeficient, q', K', P', chart', hresult⟩
  · rw [hresult]
    change ‖WithLp.toLp 2 (fun i => ((x i + ∑ k, K i k * rounded k : ℚ) : ℝ)) - u‖ ≤
      (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ))
    have hcast : WithLp.toLp 2 (fun i => ((x i + ∑ k, K i k * rounded k : ℚ) : ℝ)) =
        xR + L (fun k => z0 k) := by
      ext i
      change ((x i + ∑ k, K i k * rounded k : ℚ) : ℝ) = (x i : ℝ) + ∑ k, (K i k : ℝ) * (rounded k : ℝ)
      push_cast
      rfl
    rw [hcast, hdecomp]
    have ht := LemmaFullRankTerminal.fullRankTerminalError n d q he H L xR z0 zstar
      (4 * R * nu / tau) hfull htangent
    have hb := LemmaRecursiveErrorBudget.geometricStageError q hq G e tau ‖L‖ R hG
      (by dsimp only [e]; positivity) htau (norm_nonneg L) hL (by dsimp only [R]; positivity) hR
    exact ht.trans (hb.trans (LemmaRecursiveErrorBudget.uniformStageErrorBudget S d q p hdpos hd hq))
  · rw [hresult]
    intro child hchild
    let Hglobal := H.image active
    let fullFeature : Fin N → EuclideanSpace ℝ (Fin q) := fun i =>
      WithLp.toLp 2 (fun k => ((∑ l, v i l * K l k : ℚ) : ℝ))
    have hlift := LemmaSelectedHeavyData.selectedHeavyDataLift N n q fullFeature active H
      (z0 - zstar) (4 * nu / tau) hhull hmeasure
    obtain ⟨j0, hj0⟩ := hH
    have hi0 : active j0 ∈ Hglobal := Finset.mem_image.mpr ⟨j0, hj0, rfl⟩
    have hm (i : Fin N) (hi : i ∈ Hglobal) :
        abs (inner ℝ (fullFeature i - fullFeature (active j0)) (zstar - z0)) ≤ 4 * nu / tau := by
      have hz : zstar - z0 = -(z0 - zstar) := by abel
      rw [hz, inner_neg_right, abs_neg]
      exact hlift.2 i hi (active j0) hi0
    let nextX : Fin d → ℚ := fun i => x i + ∑ j, (P i j - P' i j) * (∑ k, K j k * rounded k)
    let nextR : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (nextX i : ℝ))
    let vr : Fin N → EuclideanSpace ℝ (Fin d) := fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))
    have hpMoment : (∑ i, Real.exp (Real.log (lambda i : ℝ) + inner ℝ (vr i) u) • vr i) ∈
        (Conway.Shared.convexOriginalNormalSpace N d vr J).orthogonal := by
      rw [LemmaRationalHeavyAdapter.logCoefficientMomentIdentity N d vr (fun i => (lambda i : ℝ))
        (fun i => by exact_mod_cast hlambda i) u]
      exact hu.2
    have hcMoment : (∑ i, Real.exp (Real.log (lambda i : ℝ) + inner ℝ (vr i) child) • vr i) ∈
        (Conway.Shared.convexOriginalNormalSpace N d vr (J ∪ Hglobal)).orthogonal := by
      rw [LemmaRationalHeavyAdapter.logCoefficientMomentIdentity N d vr (fun i => (lambda i : ℝ))
        (fun i => by exact_mod_cast hlambda i) child]
      exact hchild.2
    have hcomputed := LemmaCanonicalContinuationError.rationalContinuationStateCast d q P P' K x rounded
    have hdist := LemmaCanonicalContinuationError.canonicalContinuationRootError accuracy bits
      N d q q' S Q a v J Hglobal K P K' P' hS hN hd hQ hQb ha hv chart chart' hzero
      (fun i => Real.log (lambda i : ℝ)) xR u nextR child zstar z0 hdecomp hcomputed
      hu.1 hpMoment hchild.1 hcMoment (active j0) hi0 hlift.1 (4 * nu / tau) (by positivity) hm
    have hb := LemmaRecursiveErrorBudget.geometricStageError q hq G e tau G R hG
      (by dsimp only [e]; positivity) htau (le_of_lt hG) le_rfl (by dsimp only [R]; positivity) hR
    have hbound : G * (R * (4 * nu / tau)) ≤ e / (16 * (q : ℝ)) := by
      convert hb using 1 <;> dsimp only [nu] <;> ring
    exact hdist.trans (hbound.trans (LemmaRecursiveErrorBudget.uniformStageErrorBudget S d q p hdpos hd hq))

#print axioms actualStageError

end LemmaActualStageAccuracy

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaAbsoluteRootEndpoint

lemma absoluteRootEndpoint (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (T d : ℕ) (epsilon : ℝ)
    (root : Fin (T + 1) → EuclideanSpace ℝ (Fin d))
    (terminal : EuclideanSpace ℝ (Fin d))
    (hd : 0 < d) (hT : T ≤ d) (he : 0 ≤ epsilon)
    (hstep : ∀ i : Fin T, ‖root i.castSucc - root i.succ‖ ≤ epsilon / (8 * (d : ℝ)))
    (hterminal : ‖terminal - root (Fin.last T)‖ ≤ epsilon / (8 * (d : ℝ))) :
    ‖terminal - root 0‖ ≤ epsilon / 4 := by
  rcases assembly with ⟨endpoint, _⟩
  have hh := endpoint T d epsilon root (fun _ => 0) terminal hd hT he
    (fun i => by simpa only [zero_add] using hstep i) hterminal
  simpa only [Finset.sum_const_zero, zero_add] using hh

#print axioms absoluteRootEndpoint

end LemmaAbsoluteRootEndpoint


namespace LemmaActualStageAccuracy

lemma stateRootExistsFromStep
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (result : Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle state queries result) :
    ∃ u : EuclideanSpace ℝ (Fin d), RootAt N d v lambda state u := by
  rcases state with ⟨J,x⟩
  rcases step with ⟨q,K,P,chart,branch⟩
  obtain ⟨u,hu,hunique⟩ := LemmaComputedStateRoot.canonicalStateRootExistsUnique
    accuracy N d q v lambda J x K P chart hlambda hzero
  exact ⟨u,hu⟩

lemma actualFiniteTraceParameterAccuracy
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (heavy : Conway.Targets.convexComputedHeavyStage)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) (hlambda : ∀ i, 0 < lambda i)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (terminalQueries : List (List Bool))
    (terminal : Fin d → ℚ)
    (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ)))
    (hterminal : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states (Fin.last T)) terminalQueries (Sum.inr terminal))
    (hT : T ≤ d) (original : EuclideanSpace ℝ (Fin d))
    (horiginal : LemmaComputedStateRoot.Moment N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) (fun i => (lambda i : ℝ)) original = 0) :
    ‖WithLp.toLp 2 (fun l => (terminal l : ℝ)) - original‖ ≤ 1 / (4 * (2 : ℝ) ^ p) := by
  classical
  by_cases hd0 : d = 0
  · subst d
    have heq : WithLp.toLp 2 (fun l => (terminal l : ℝ)) = original := Subsingleton.elim _ _
    rw [heq, sub_self, norm_zero]
    positivity
  have hdpos : 0 < d := by omega
  let Step := Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
  have htransaction (i : Fin (T+1)) : ∃ words result, Step (states i) words result := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨terminalQueries,Sum.inr terminal,hterminal⟩
    · exact ⟨queries j,Sum.inl (states j.succ),hsteps j⟩
  have hexists (i : Fin (T+1)) : ∃ u : EuclideanSpace ℝ (Fin d), RootAt N d v lambda (states i) u := by
    obtain ⟨words,result,hs⟩ := htransaction i
    exact stateRootExistsFromStep accuracy N d S p v lambda objectiveOracle probabilityOracle
      hlambda hzero (states i) words result hs
  choose root hroot using hexists
  have hlocal (i : Fin T) : ‖root i.castSucc - root i.succ‖ ≤ (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ)) := by
    have hh := actualStageError accuracy bits heavy N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hN hd hdpos hQ hQb ha hv hlambda hzero (states i.castSucc) (queries i) (Sum.inl (states i.succ))
      (hsteps i) (root i.castSucc) (hroot i.castSucc)
    exact hh (root i.succ) (hroot i.succ)
  have hlast : ‖WithLp.toLp 2 (fun l => (terminal l : ℝ)) - root (Fin.last T)‖ ≤
      (1 / (2 : ℝ) ^ p) / (8 * (d : ℝ)) :=
    actualStageError accuracy bits heavy N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hN hd hdpos hQ hQb ha hv hlambda hzero (states (Fin.last T)) terminalQueries (Sum.inr terminal)
      hterminal (root (Fin.last T)) (hroot (Fin.last T))
  obtain ⟨firstWords,firstResult,hfirst⟩ := htransaction 0
  rw [hstart] at hfirst
  rcases hfirst with ⟨q,K,P,chart,branch⟩
  have hroot0 := hroot 0
  rw [hstart] at hroot0
  have hinit : root 0 = original := LemmaComputedStateRoot.initialStateRootMatchesOriginal
    accuracy N d q v lambda K P chart hlambda hzero original (root 0) horiginal hroot0.2
  have hfinal := LemmaAbsoluteRootEndpoint.absoluteRootEndpoint assembly T d (1 / (2 : ℝ) ^ p)
    root (WithLp.toLp 2 (fun l => (terminal l : ℝ))) hdpos hT (by positivity) hlocal hlast
  rw [hinit] at hfinal
  convert hfinal using 1 <;> ring

#print axioms stateRootExistsFromStep
#print axioms actualFiniteTraceParameterAccuracy

end LemmaActualStageAccuracy

set_option maxHeartbeats 2000000

namespace LemmaFinitePrefixTrace

lemma appendContinuation {State Query Output : Type}
    (Step : State → Query → Sum State Output → Prop)
    (T : ℕ) (states : Fin (T + 1) → State) (queries : Fin T → Query)
    (next : State) (query : Query)
    (steps : ∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ)))
    (lastStep : Step (states (Fin.last T)) query (Sum.inl next)) :
    ∀ i : Fin (T + 1),
      Step ((Fin.snoc (α := fun _ => State) states next) i.castSucc) ((Fin.snoc (α := fun _ => Query) queries query) i)
        (Sum.inl ((Fin.snoc (α := fun _ => State) states next) i.succ)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last] using lastStep
  · simpa only [Fin.snoc_castSucc, Fin.succ_castSucc] using steps j

lemma completeTraceOfReachedBounds {State Query Output : Type}
    (Step : State → Query → Sum State Output → Prop) (initial : State) (bound : ℕ)
    (prefixBound : ∀ (T : ℕ) (states : Fin (T + 1) → State) (queries : Fin T → Query),
      states 0 = initial →
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) → T ≤ bound)
    (prefixProgress : ∀ (T : ℕ) (states : Fin (T + 1) → State) (queries : Fin T → Query),
      states 0 = initial →
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) →
      ∃ query result, Step (states (Fin.last T)) query result) :
    ∃ (T : ℕ) (states : Fin (T + 1) → State) (queries : Fin T → Query)
        (terminalQuery : Query) (terminal : Output),
      states 0 = initial ∧
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) ∧
      Step (states (Fin.last T)) terminalQuery (Sum.inr terminal) := by
  classical
  by_contra noComplete
  have prefixes (T : ℕ) : ∃ (states : Fin (T + 1) → State) (queries : Fin T → Query),
      states 0 = initial ∧
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) := by
    induction T with
    | zero =>
      exact ⟨fun _ => initial, Fin.elim0, rfl, fun i => Fin.elim0 i⟩
    | succ T ih =>
      obtain ⟨states, queries, hstart, hsteps⟩ := ih
      obtain ⟨query, result, hlast⟩ := prefixProgress T states queries hstart hsteps
      cases result with
      | inr output =>
        exact False.elim (noComplete ⟨T, states, queries, query, output, hstart, hsteps, hlast⟩)
      | inl next =>
        refine ⟨Fin.snoc (α := fun _ => State) states next, Fin.snoc (α := fun _ => Query) queries query, ?_, ?_⟩
        · change (Fin.snoc (α := fun _ => State) states next) (Fin.castSucc (0 : Fin (T + 1))) = initial
          simpa only [Fin.snoc_castSucc] using hstart
        · exact appendContinuation Step T states queries next query hsteps hlast
  obtain ⟨states, queries, hstart, hsteps⟩ := prefixes (bound + 1)
  have hh := prefixBound (bound + 1) states queries hstart hsteps
  omega

#print axioms appendContinuation
#print axioms completeTraceOfReachedBounds

end LemmaFinitePrefixTrace

namespace LemmaComputedFiniteTrace

lemma computedFiniteTraceExists
    (prefixContract : Conway.Targets.convexRecursivePrefixInvariants) :
  ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ)
      (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
      (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ)),
    2 ≤ S → 0 < N → N ≤ S → d ≤ S →
    0 < Q → Q ≤ 2 ^ S →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) →
    (∀ i, 0 < lambda i) →
    (∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i j => (h i j : ℝ)))) →
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift
          (fun j => (objectiveOracle n q precision h weights shift j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z +
          1 / (2 : ℝ) ^ precision) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      let terms : Fin n → ℝ := fun i => (weights i : ℝ) * Real.exp
        ((shift i : ℝ) + Finset.sum Finset.univ (fun j => (h i j : ℝ) * (z j : ℝ)))
      ∀ i, abs ((probabilityOracle n q precision h weights shift z i : ℝ) -
        terms i / Finset.sum Finset.univ terms) ≤ 1 / (2 : ℝ) ^ precision) →
    let Step := Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle
    ∃ (T : ℕ) (states : Fin (T + 1) → Finset (Fin N) × (Fin d → ℚ))
        (queries : Fin T → List (List Bool)) (terminalQueries : List (List Bool))
        (terminal : Fin d → ℚ),
      states 0 = (∅, 0) ∧
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) ∧
      Step (states (Fin.last T)) terminalQueries (Sum.inr terminal) := by
  intro N d S Q p a v lambda objectiveOracle probabilityOracle
    hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
  dsimp only
  apply LemmaFinitePrefixTrace.completeTraceOfReachedBounds
    (Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle) (∅, 0) d
  · intro T states queries hstart hsteps
    exact (prefixContract N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
      T states queries hstart hsteps).1
  · intro T states queries hstart hsteps
    have h := prefixContract N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
      T states queries hstart hsteps
    exact h.2.2.2.2.1 (Fin.last T)

#print axioms computedFiniteTraceExists

end LemmaComputedFiniteTrace


namespace LemmaActualRecursionAccuracy

lemma actualRecursionParameterAccuracy
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (heavy : Conway.Targets.convexComputedHeavyStage)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (prefixContract : Conway.Targets.convexRecursivePrefixInvariants) :
  ∀ (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ)
      (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
      (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
      (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
        (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ)),
    2 ≤ S → 0 < N → N ≤ S → d ≤ S →
    0 < Q → Q ≤ 2 ^ S →
    (∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S)) →
    (∀ i j, v i j = (a i j : ℚ) / (Q : ℚ)) →
    (∀ i, 0 < lambda i) →
    (∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S) →
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun j => (v i j : ℝ))))) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      (0 : Fin q → ℝ) ∈ interior (convexHull ℝ
        (Set.range (fun i j => (h i j : ℝ)))) →
      ∀ z : Fin q → ℝ,
        Conway.Shared.convexShiftedObjective n q h weights shift
          (fun j => (objectiveOracle n q precision h weights shift j : ℝ)) ≤
        Conway.Shared.convexShiftedObjective n q h weights shift z +
          1 / (2 : ℝ) ^ precision) →
    (∀ (n q precision : ℕ) (h : Fin n → Fin q → ℚ)
        (weights shift : Fin n → ℚ) (z : Fin q → ℚ),
      0 < n → (∀ i, 0 < weights i) →
      let terms : Fin n → ℝ := fun i => (weights i : ℝ) * Real.exp
        ((shift i : ℝ) + Finset.sum Finset.univ (fun j => (h i j : ℝ) * (z j : ℝ)))
      ∀ i, abs ((probabilityOracle n q precision h weights shift z i : ℝ) -
        terms i / Finset.sum Finset.univ terms) ≤ 1 / (2 : ℝ) ^ precision) →
    let Step := Conway.Shared.convexRecursiveStage N d S p v lambda
      objectiveOracle probabilityOracle
    ∃ (T : ℕ) (states : Fin (T + 1) → Finset (Fin N) × (Fin d → ℚ))
        (queries : Fin T → List (List Bool)) (terminalQueries : List (List Bool))
        (terminal : Fin d → ℚ),
      states 0 = (∅, 0) ∧
      (∀ i : Fin T, Step (states i.castSucc) (queries i) (Sum.inl (states i.succ))) ∧
      Step (states (Fin.last T)) terminalQueries (Sum.inr terminal) ∧ T ≤ d ∧
      ∀ root : EuclideanSpace ℝ (Fin d),
        (∑ i, ((lambda i : ℝ) * Real.exp (∑ j, (v i j : ℝ) * root j)) •
          WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0 →
        ‖WithLp.toLp 2 (fun j => (terminal j : ℝ)) - root‖ ≤ 1 / (4 * (2 : ℝ) ^ p)
 := by
  intro N d S Q p a v lambda objectiveOracle probabilityOracle
    hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
  dsimp only
  obtain ⟨T,states,queries,terminalQueries,terminal,hstart,hsteps,hterminal⟩ :=
    LemmaComputedFiniteTrace.computedFiniteTraceExists prefixContract
      N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
  have hprefix := prefixContract N d S Q p a v lambda objectiveOracle probabilityOracle
    hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
    T states queries hstart hsteps
  refine ⟨T,states,queries,terminalQueries,terminal,hstart,hsteps,hterminal,hprefix.1,?_⟩
  intro root hroot
  apply LemmaActualStageAccuracy.actualFiniteTraceParameterAccuracy accuracy bits heavy assembly
    N d S Q p a v lambda objectiveOracle probabilityOracle hS hN hd hQpos hQ ha hv hlambda hzero
    T states queries terminalQueries terminal hstart hsteps hterminal hprefix.1 root
  change (∑ i, ((lambda i : ℝ) * Real.exp
    (inner ℝ (WithLp.toLp 2 (fun j => (v i j : ℝ))) root)) •
      WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0
  have hscore (i : Fin N) : inner ℝ (WithLp.toLp 2 (fun j => (v i j : ℝ))) root =
      ∑ j, (v i j : ℝ) * root j := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hscore]
  exact hroot

#print axioms actualRecursionParameterAccuracy

end LemmaActualRecursionAccuracy

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaActualQueryRadius

lemma binaryPositiveRationalBounds (S : ℕ) (r : ℚ) (hr : 0 < r)
    (hn : r.num.natAbs ≤ 2 ^ S) (hd : r.den ≤ 2 ^ S) :
    1 / (2 : ℝ) ^ S ≤ (r : ℝ) ∧ (r : ℝ) ≤ (2 : ℝ) ^ S := by
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  have hnum1 : (1 : ℝ) ≤ (r.num : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr hnum)
  have hnumAbs : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hnum.le
  have hnumUp : (r.num : ℝ) ≤ (2 : ℝ) ^ S := by
    have hh : (r.num.natAbs : ℤ) ≤ ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast hn
    rw [hnumAbs] at hh
    exact_mod_cast hh
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hden1 : (1 : ℝ) ≤ r.den := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr r.den_ne_zero)
  have hdenUp : (r.den : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hd
  have heq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast (Rat.num_div_den r).symm
  rw [heq]
  constructor
  · exact (one_div_le_one_div_of_le hden hdenUp).trans
      (div_le_div_of_nonneg_right hnum1 hden.le)
  · exact (div_le_self (by linarith : (0 : ℝ) ≤ (r.num : ℝ)) hden1).trans hnumUp

lemma binaryLogPriorBound (S : ℕ) (r : ℚ) (hr : 0 < r)
    (hn : r.num.natAbs ≤ 2 ^ S) (hd : r.den ≤ 2 ^ S) :
    abs (Real.log (r : ℝ)) ≤ (S : ℝ) := by
  have hb := binaryPositiveRationalBounds S r hr hn hd
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hup := Real.log_le_log hrR hb.2
  rw [Real.log_pow] at hup
  have hlo := Real.log_le_log (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ S) hb.1
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by positivity : (2 : ℝ) ^ S ≠ 0),
    Real.log_one, Real.log_pow] at hlo
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hprod : (S : ℝ) * Real.log 2 ≤ S := by nlinarith [Nat.cast_nonneg (α := ℝ) S]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma expMassPositive {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    0 < ∑ i : Fin N, Real.exp (f i) := by
  haveI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos (f i)) Finset.univ_nonempty

lemma logMassShiftUpper {N : ℕ} (hN : 0 < N) (f g : Fin N → ℝ) (K : ℝ)
    (h : ∀ i : Fin N, f i ≤ g i + K) :
    Real.log (∑ i : Fin N, Real.exp (f i)) ≤
      Real.log (∑ i : Fin N, Real.exp (g i)) + K := by
  have hm : (∑ i : Fin N, Real.exp (f i)) ≤
      (∑ i : Fin N, Real.exp (g i)) * Real.exp K := by
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => Real.exp_le_exp.mpr (h i))
    simpa only [Real.exp_add, Finset.sum_mul] using hh
  have hl := Real.log_le_log (expMassPositive hN f) hm
  rw [Real.log_mul (ne_of_gt (expMassPositive hN g)) (Real.exp_ne_zero K), Real.log_exp] at hl
  exact hl

lemma rawRadiusFromActualFeatureHeight
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (n q S D : ℕ) (a : Fin n → Fin q → ℤ)
    (h : Fin n → EuclideanSpace ℝ (Fin q)) (ell : Fin n → ℝ)
    (I epsilon : ℝ) (raw : EuclideanSpace ℝ (Fin q))
    (hS : 2 ≤ S) (hn : 0 < n) (hnS : n ≤ S) (hqS : q ≤ S)
    (hD : 0 < D) (hDb : D ≤ 2 ^ (6 * S ^ 2))
    (ha : ∀ i k, (a i k).natAbs ≤ 2 ^ (6 * S ^ 2))
    (hcoords : ∀ i k, h i k = (a i k : ℝ) / (D : ℝ))
    (hinterior : (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (Set.range h)))
    (hell : ∀ i, abs (ell i) ≤ I) (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (hgap : Real.log (∑ i, Real.exp (ell i + inner ℝ (h i) raw)) ≤
      Real.log (∑ i, Real.exp (ell i)) + epsilon) :
    ‖raw‖ ≤ (Real.log (n : ℝ) + 2 * I + 1) * (2 : ℝ) ^ (20 * S ^ 3) := by
  classical
  rcases bits with ⟨⟨_,_,_,_,_,_,_,radius⟩,_⟩
  have hball := radius S n q D a h hS hnS hqS hD hDb ha hcoords hinterior
  rcases analytic with ⟨_,_,_,_,coercive,_,_,_,_,_,_,pointRadius,_⟩
  let F : EuclideanSpace ℝ (Fin q) → ℝ := fun z => Real.log (∑ i, Real.exp (ell i + inner ℝ (h i) z))
  have hF0 : F 0 = Real.log (∑ i, Real.exp (ell i)) := by simp [F]
  have hzeroUpper : F 0 ≤ Real.log (n : ℝ) + I := by
    rw [hF0]
    have hh := logMassShiftUpper hn ell (fun _ => 0) I (fun i => by simpa only [zero_add] using (abs_le.mp (hell i)).2)
    simpa using hh
  have hcoercive := coercive n q h ell (-I) (1 / (2 : ℝ) ^ (20 * S ^ 3)) hn
    (by positivity) hball (fun i => by linarith [(abs_le.mp (hell i)).1])
  have hraw := pointRadius q F (-I) (Real.log (n : ℝ) + I)
    (1 / (2 : ℝ) ^ (20 * S ^ 3)) epsilon raw (by positivity) he0 hzeroUpper hcoercive
    (by rw [hF0]; exact hgap)
  calc
    ‖raw‖ ≤ _ := hraw
    _ ≤ (Real.log (n : ℝ) + 2 * I + 1) * (2 : ℝ) ^ (20 * S ^ 3) := by
      have hp : (0 : ℝ) < (2 : ℝ) ^ (20 * S ^ 3) := by positivity
      field_simp
      nlinarith

#print axioms binaryPositiveRationalBounds
#print axioms binaryLogPriorBound
#print axioms rawRadiusFromActualFeatureHeight

end LemmaActualQueryRadius


namespace LemmaCanonicalQueryRadius

lemma activeEnumerationInterior
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (N d q n : ℕ) (v : Fin N → Fin d → ℚ) (J : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hq : 0 < q) (active : Fin n → Fin N)
    (hactive : ∀ i, (∃ j, active j = i) ↔ (fun k => ∑ l, v i l * K l k) ≠ 0)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ)))))) :
    (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun k => ((∑ l, v (active i) l * K l k : ℚ) : ℝ))))) := by
  classical
  let h : Fin N → Fin q → ℚ := fun i k => ∑ l, v i l * K l k
  let he : Fin N → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
  have hcast (i : Fin N) : he i = 0 ↔ h i = 0 := by
    constructor
    · intro hz
      funext k
      have hk := congrArg (fun w : EuclideanSpace ℝ (Fin q) => w k) hz
      change (h i k : ℝ) = 0 at hk
      change h i k = 0
      exact_mod_cast hk
    · intro hz
      ext k
      change (h i k : ℝ) = 0
      rw [congrFun hz k]
      norm_num
  have hImage : Set.range (fun j => he (active j)) = he '' {i | he i ≠ 0} := by
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      refine ⟨active j,?_,rfl⟩
      intro hz
      exact (hactive (active j)).mp ⟨j,rfl⟩ ((hcast (active j)).mp hz)
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj⟩ := (hactive i).mpr (fun hz => hi ((hcast i).mpr hz))
      exact ⟨j,congrArg he hj⟩
  have hh := (LemmaCanonicalActiveDomain.canonicalActiveDomain accuracy N d q v J K P chart hq hzero).2
  change (0 : EuclideanSpace ℝ (Fin q)) ∈ interior (convexHull ℝ (Set.range (fun j => he (active j))))
  rw [hImage]
  exact hh

lemma canonicalRawObjectiveRadius
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d q n S Q precision : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ) (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N) (raw : Fin q → ℚ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hq : 0 < q) (hn : 0 < n) (hinj : Function.Injective active)
    (hactive : ∀ i, (∃ j, active j = i) ↔ (fun k => ∑ l, v i l * K l k) ≠ 0)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (hobjective : ∀ z : Fin q → ℝ,
      Conway.Shared.convexShiftedObjective n q (fun i k => ∑ l, v (active i) l * K l k)
        (fun i => lambda (active i)) (fun i => ∑ l, v (active i) l * x l) (fun k => (raw k : ℝ)) ≤
      Conway.Shared.convexShiftedObjective n q (fun i k => ∑ l, v (active i) l * K l k)
        (fun i => lambda (active i)) (fun i => ∑ l, v (active i) l * x l) z + 1 / (2 : ℝ) ^ precision) :
    let G : ℝ := (2 : ℝ) ^ (1000 * (S+1)^4)
    ‖WithLp.toLp 2 (fun k => (raw k : ℝ))‖ ≤
      4 * G ^ 2 * (1 + ‖WithLp.toLp 2 (fun l => (x l : ℝ))‖) := by
  classical
  let G : ℝ := (2 : ℝ) ^ (1000 * (S+1)^4)
  let A : ℝ := (2 : ℝ) ^ (5 * S ^ 2)
  let xR : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun l => (x l : ℝ))
  let h : Fin n → Fin q → ℚ := fun i k => ∑ l, v (active i) l * K l k
  let he : Fin n → EuclideanSpace ℝ (Fin q) := fun i => WithLp.toLp 2 (fun k => (h i k : ℝ))
  let shift : Fin n → ℚ := fun i => ∑ l, v (active i) l * x l
  let ell : Fin n → ℝ := fun i => Real.log (lambda (active i) : ℝ) + (shift i : ℝ)
  let I : ℝ := S + A * ‖xR‖
  have hnS : n ≤ S := (by simpa using Fintype.card_le_of_injective active hinj : n ≤ N).trans hN
  have hqS : q ≤ S := by rcases chart with ⟨r,rows,pivot,free,hrq,rest⟩; omega
  obtain ⟨D,hD,hDb,hfeature⟩ := LemmaCanonicalChartHeights.canonicalFeatureHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  choose nums hnums hcoords using hfeature
  have hcoordinates (i : Fin n) (k : Fin q) : he i k = (nums (active i) k : ℝ) / (D : ℝ) := by
    change ((∑ l, v (active i) l * K l k : ℚ) : ℝ) = (nums (active i) k : ℝ) / (D : ℝ)
    exact_mod_cast hcoords (active i) k
  have hinterior := activeEnumerationInterior accuracy N d q n v J K P chart hq active hactive hzero
  have hnodes := LemmaCanonicalTransportBudget.originalNodeNormBound N d S Q a v hS hd hQ ha hv
  have hs (i : Fin n) : (shift i : ℝ) = inner ℝ
      (WithLp.toLp 2 (fun l => (v (active i) l : ℝ))) xR := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    change ((∑ l, v (active i) l * x l : ℚ) : ℝ) = ∑ l, (x l : ℝ) * (v (active i) l : ℝ)
    push_cast
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hell (i : Fin n) : abs (ell i) ≤ I := by
    have hl := LemmaActualQueryRadius.binaryLogPriorBound S (lambda (active i)) (hlambda (active i))
      (hlambdabits (active i)).1 (hlambdabits (active i)).2
    have hvx : abs (shift i : ℝ) ≤ A * ‖xR‖ := by
      rw [hs]
      have hi : abs (inner ℝ (WithLp.toLp 2 (fun l => (v (active i) l : ℝ))) xR) ≤
          ‖WithLp.toLp 2 (fun l => (v (active i) l : ℝ))‖ * ‖xR‖ := by
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ)
          (WithLp.toLp 2 (fun l => (v (active i) l : ℝ))) xR)
      exact hi.trans (mul_le_mul_of_nonneg_right (hnodes (active i)) (norm_nonneg xR))
    exact (abs_add_le _ _).trans (add_le_add hl hvx)
  have hgap := hobjective (fun _ => 0)
  change Conway.Shared.convexShiftedObjective n q h (fun i => lambda (active i)) shift
    (fun k => ((WithLp.toLp 2 (fun k => (raw k : ℝ)) : EuclideanSpace ℝ (Fin q)) k)) ≤
      Conway.Shared.convexShiftedObjective n q h (fun i => lambda (active i)) shift
        (fun k => (0 : EuclideanSpace ℝ (Fin q)) k) + 1 / (2 : ℝ) ^ precision at hgap
  rw [LemmaRationalHeavyAdapter.rationalObjectiveIdentity n q h (fun i => lambda (active i)) shift
    (fun i => hlambda (active i)) (WithLp.toLp 2 (fun k => (raw k : ℝ))),
    LemmaRationalHeavyAdapter.rationalObjectiveIdentity n q h (fun i => lambda (active i)) shift
      (fun i => hlambda (active i)) (0 : EuclideanSpace ℝ (Fin q))] at hgap
  simp only [inner_zero_right, add_zero] at hgap
  have hepsilon : (1 : ℝ) / (2 : ℝ) ^ precision ≤ 1 := by
    apply (div_le_one₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ precision)).mpr
    exact one_le_pow₀ (by norm_num)
  have hraw := LemmaActualQueryRadius.rawRadiusFromActualFeatureHeight bits analytic n q S D
    (fun i k => nums (active i) k) he ell I (1 / (2 : ℝ) ^ precision)
    (WithLp.toLp 2 (fun k => (raw k : ℝ))) hS hn hnS hqS hD hDb
    (fun i k => hnums (active i) k) hcoordinates hinterior hell (by positivity)
    hepsilon hgap
  have h23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
  have hG1 : (1 : ℝ) ≤ G := one_le_pow₀ (by norm_num)
  have hRho : (2 : ℝ) ^ (20 * S ^ 3) ≤ G :=
    (pow_le_pow_right₀ (by norm_num) (by omega : 20 * S ^ 3 ≤ 40 * S ^ 3)).trans
      (LemmaRecursiveErrorBudget.recoveryFitsGeometryBudget S hS)
  have hA : A ≤ G := (pow_le_pow_right₀ (by norm_num) (by omega : 5*S^2 ≤ 20*S^3)).trans hRho
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS20 : S ≤ 20 * S ^ 3 := by omega
  have hSG : (S : ℝ) ≤ G :=
    (by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := S))) : (S : ℝ) ≤ (2 : ℝ) ^ S).trans
      ((pow_le_pow_right₀ (by norm_num) hS20).trans hRho)
  have hlogn : Real.log (n : ℝ) ≤ G := by
    have hh := Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)
    have hnR : (n : ℝ) ≤ S := by exact_mod_cast hnS
    linarith
  have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr hn))
  calc
    ‖WithLp.toLp 2 (fun k => (raw k : ℝ))‖ ≤ _ := hraw
    _ ≤ (G + 2 * (G + G * ‖xR‖) + 1) * G := by dsimp only [I]; gcongr
    _ ≤ 4 * G ^ 2 * (1 + ‖xR‖) := by
      have h1 := mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hG1) (sub_nonneg.mpr hG1)
      have h2 := mul_nonneg (sq_nonneg G) (norm_nonneg xR)
      nlinarith

#print axioms activeEnumerationInterior
#print axioms canonicalRawObjectiveRadius

end LemmaCanonicalQueryRadius

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaReachedStateNorm

lemma orthogonalStateNormLeRoot (d : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (x u : EuclideanSpace ℝ (Fin d)) (hx : x ∈ V.orthogonal) (hu : u - x ∈ V) :
    ‖x‖ ≤ ‖u‖ := by
  have hinner : inner ℝ x (u - x) = 0 :=
    (real_inner_comm _ _).trans (Submodule.inner_right_of_mem_orthogonal hu hx)
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hinner
  have hc : inner ℝ x u ≤ ‖x‖ * ‖u‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x u)
  have hx0 := norm_nonneg x
  have hu0 := norm_nonneg u
  by_cases hz : ‖x‖ = 0
  · simpa only [hz] using hu0
  · have hp : 0 < ‖x‖ := lt_of_le_of_ne hx0 (Ne.symm hz)
    nlinarith

lemma finiteRootDrift (T d : ℕ) (root : Fin (T+1) → EuclideanSpace ℝ (Fin d))
    (C : ℝ) (hstep : ∀ i : Fin T, ‖root i.castSucc - root i.succ‖ ≤ C) :
    ∀ i : Fin (T+1), ‖root i - root 0‖ ≤ (i.val : ℝ) * C := by
  intro i
  refine Fin.induction ?_ (fun j ih => ?_) i
  · simp
  · calc
      ‖root j.succ - root 0‖ = ‖(root j.succ - root j.castSucc) + (root j.castSucc - root 0)‖ := by
        congr 1
        abel
      _ ≤ ‖root j.succ - root j.castSucc‖ + ‖root j.castSucc - root 0‖ := norm_add_le _ _
      _ ≤ C + (j.val : ℝ) * C := add_le_add (by simpa only [norm_sub_rev] using hstep j) ih
      _ = ((j.succ).val : ℝ) * C := by simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

lemma stateNormFromRootDrift (T d : ℕ)
    (state root : Fin (T+1) → EuclideanSpace ℝ (Fin d))
    (V : Fin (T+1) → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hstate : ∀ i, state i ∈ (V i).orthogonal)
    (hroot : ∀ i, root i - state i ∈ V i)
    (C : ℝ) (hstep : ∀ i : Fin T, ‖root i.castSucc - root i.succ‖ ≤ C) :
    ∀ i : Fin (T+1), ‖state i‖ ≤ ‖root 0‖ + (i.val : ℝ) * C := by
  intro i
  calc
    ‖state i‖ ≤ ‖root i‖ := orthogonalStateNormLeRoot d (V i) (state i) (root i) (hstate i) (hroot i)
    _ = ‖root 0 + (root i - root 0)‖ := by congr 1; abel
    _ ≤ ‖root 0‖ + ‖root i - root 0‖ := norm_add_le _ _
    _ ≤ _ := add_le_add le_rfl (finiteRootDrift T d root C hstep i)

#print axioms orthogonalStateNormLeRoot
#print axioms finiteRootDrift
#print axioms stateNormFromRootDrift

end LemmaReachedStateNorm


namespace LemmaActualStoredGrowth

lemma projectedIncrementNormLe (N d q q' : ℕ)
    (v : Fin N → Fin d → ℚ) (J J' : Finset (Fin N))
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (K' : Matrix (Fin d) (Fin q') ℚ) (P' : Matrix (Fin d) (Fin d) ℚ)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (chart' : Conway.Shared.convexCanonicalNormalChart N d q' v J' K' P')
    (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J) :
    ‖WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => y l)) -
      WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => y l))‖ ≤ ‖y‖ := by
  let V' := Conway.Shared.convexOriginalNormalSpace N d
    (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J'
  let py := WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => y l))
  have hdecomp := LemmaCanonicalProjectorBridge.canonicalChartOrthogonalDecomposition N d q' v J' K' P' chart' y
  rw [LemmaCanonicalChildTransport.canonicalProjectionFixesNormal N d q v J K P chart y hy]
  apply LemmaReachedStateNorm.orthogonalStateNormLeRoot d V' (y-py) y hdecomp.2
  have heq : y - (y-py) = py := by abel
  rw [heq]
  exact hdecomp.1

lemma roundedQueryRadius (q S F : ℕ) (raw rounded : Fin q → ℚ) (R : ℝ)
    (hq : q ≤ S) (hF : S ≤ F) (hR : 1 ≤ R)
    (hraw : ‖WithLp.toLp 2 (fun k => (raw k : ℝ))‖ ≤ R)
    (hgrid : ∀ k, abs (rounded k - raw k) ≤ 1 / (2 : ℚ) ^ F) :
    ‖WithLp.toLp 2 (fun k => (rounded k : ℝ))‖ ≤ 2 * R := by
  have hround := LemmaRationalHeavyAdapter.rationalGridEuclideanBound q F raw rounded hgrid
  have hqpow : (q : ℝ) ≤ (2 : ℝ) ^ F := by
    exact_mod_cast hq.trans (hF.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := F))))
  have hsmall : (q : ℝ) / (2 : ℝ) ^ F ≤ 1 := (div_le_one₀ (by positivity)).mpr hqpow
  calc
    ‖WithLp.toLp 2 (fun k => (rounded k : ℝ))‖ ≤
      ‖WithLp.toLp 2 (fun k => (raw k : ℝ))‖ +
        ‖WithLp.toLp 2 (fun k => (rounded k : ℝ)) - WithLp.toLp 2 (fun k => (raw k : ℝ))‖ := by
          have hh := norm_add_le (WithLp.toLp 2 (fun k => (raw k : ℝ)))
            (WithLp.toLp 2 (fun k => (rounded k : ℝ)) - WithLp.toLp 2 (fun k => (raw k : ℝ)))
          convert hh using 1 <;> congr 1 <;> abel
    _ ≤ R + 1 := add_le_add hraw (hround.trans hsmall)
    _ ≤ 2 * R := by linarith

lemma growthFactorBound (G : ℝ) (hG : 2 ≤ G) : 1 + 8 * G ^ 3 ≤ G ^ 10 := by
  have hG0 : 0 ≤ G := by linarith
  have hG1 : 1 ≤ G := by linarith
  have h3 : 1 ≤ G ^ 3 := one_le_pow₀ hG1
  have h7 : 9 ≤ G ^ 7 := (by norm_num : (9 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hG 7)
  have hp := mul_nonneg (sub_nonneg.mpr h7) (pow_nonneg hG0 3)
  have heq : G ^ 10 = G ^ 7 * G ^ 3 := by rw [← pow_add]
  rw [heq]
  nlinarith

lemma storedNormGrowth (d q : ℕ) (x s : EuclideanSpace ℝ (Fin d))
    (rounded : EuclideanSpace ℝ (Fin q)) (G : ℝ) (hG : 2 ≤ G)
    (hs : ‖s‖ ≤ G * ‖rounded‖)
    (hrounded : ‖rounded‖ ≤ 2 * (4 * G ^ 2 * (1 + ‖x‖))) :
    1 + ‖x+s‖ ≤ G ^ 10 * (1 + ‖x‖) := by
  have hG0 : 0 ≤ G := by linarith
  calc
    1 + ‖x+s‖ ≤ 1 + (‖x‖ + ‖s‖) := add_le_add le_rfl (norm_add_le _ _)
    _ ≤ 1 + (‖x‖ + G * (2 * (4 * G ^ 2 * (1 + ‖x‖)))) :=
      add_le_add le_rfl (add_le_add le_rfl (hs.trans (mul_le_mul_of_nonneg_left hrounded hG0)))
    _ = (1 + 8 * G ^ 3) * (1 + ‖x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (growthFactorBound G hG) (by positivity)

#print axioms projectedIncrementNormLe
#print axioms roundedQueryRadius
#print axioms growthFactorBound
#print axioms storedNormGrowth

end LemmaActualStoredGrowth


namespace LemmaActualStoredGrowth

lemma actualContinuationNormGrowth
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (state next : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      state queries (Sum.inl next)) :
    let G : ℝ := (2 : ℝ) ^ (1000 * (S+1)^4)
    1 + ‖WithLp.toLp 2 (fun l => (next.2 l : ℝ))‖ ≤
      G ^ 10 * (1 + ‖WithLp.toLp 2 (fun l => (state.2 l : ℝ))‖) := by
  classical
  rcases state with ⟨J,x⟩
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q,K,P,chart,branch⟩
  rcases branch with ⟨hq,hqueries,hresult⟩ | ⟨hq,n,active,raw,rounded,
    numerator,approximate,hn,hinj,hactive,hraw,happroximate,hqueries,
    hobjective,hgrid,hround,hprobability,hbranch⟩
  · cases hresult
  rcases hbranch with ⟨hfull,hresult⟩ | ⟨hdeficient,q',K',P',chart',hresult⟩
  · cases hresult
  let G : ℝ := (2 : ℝ) ^ (1000 * (S+1)^4)
  let xR : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun l => (x l : ℝ))
  let z0 : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun k => (rounded k : ℝ))
  let L := LemmaCanonicalKernelNorm.kernelMap d q (fun l k => (K l k : ℝ))
  let y := L (fun k => z0 k)
  let s := WithLp.toLp 2 ((P.map (Rat.castHom ℝ)).mulVec (fun l => y l)) -
    WithLp.toLp 2 ((P'.map (Rat.castHom ℝ)).mulVec (fun l => y l))
  have hG2 : (2 : ℝ) ≤ G := by
    have he : 1 ≤ 1000 * (S+1)^4 := by
      have hh : 0 < 1000 * (S+1)^4 := by positivity
      omega
    exact (by simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he))
  have hG1 : (1 : ℝ) ≤ G := by linarith
  have hG0 : (0 : ℝ) ≤ G := by linarith
  have hqS : q ≤ S := by rcases chart with ⟨r,rows,pivot,free,hrq,rest⟩; omega
  have hrawR := LemmaCanonicalQueryRadius.canonicalRawObjectiveRadius accuracy bits analytic
    N d q n S Q (2 * (p+S+3) + 8 * (1000*(S+1)^4) + 4*S + 32) a v lambda J x K P active raw
    hS hN hd hQ hQb ha hv hlambda hlambdabits chart hq hn hinj hactive hzero hobjective
  have hR1 : (1 : ℝ) ≤ 4 * G ^ 2 * (1 + ‖xR‖) := by
    have hg := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hG1
    nlinarith [norm_nonneg xR]
  have hrounded := roundedQueryRadius q S
    (2 * (p+S+3) + 16 * (1000*(S+1)^4) + 16*S + 64)
    raw rounded (4 * G ^ 2 * (1+‖xR‖)) hqS (by omega) hR1 hrawR hround
  have hL : ‖L‖ ≤ G := by
    have hh := LemmaCanonicalKernelNorm.canonicalKernelMapNorm bits N d q S Q a v J K P
      hS hd hQ hQb ha hv chart
    have h23 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
    exact hh.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : 6*S^2 ≤ 40*S^3)).trans (LemmaRecursiveErrorBudget.recoveryFitsGeometryBudget S hS))
  have hy : y ∈ Conway.Shared.convexOriginalNormalSpace N d
      (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))) J := by
    have hcoords := (LemmaChartCoordinates.canonicalChartKernelRange N d q v J K P chart).2
    have hh : y ∈ Set.range (fun z : Fin q → ℝ => WithLp.toLp 2 (fun i => ∑ k, (K i k : ℝ) * z k)) :=
      ⟨fun k => z0 k,rfl⟩
    rw [hcoords] at hh
    exact hh
  have hs : ‖s‖ ≤ G * ‖z0‖ :=
    (projectedIncrementNormLe N d q q' v J _ K P K' P' chart chart' y hy).trans
      ((L.le_opNorm (fun k => z0 k)).trans
        (mul_le_mul hL (LemmaFullRankTerminal.euclideanControlsCoordinateSupNorm q z0) (norm_nonneg _) hG0))
  have hnext := Sum.inl.inj hresult
  rw [hnext]
  change 1 + ‖WithLp.toLp 2 (fun i => ((x i + ∑ j, (P i j-P' i j) * (∑ k, K j k * rounded k) : ℚ) : ℝ))‖ ≤ _
  rw [LemmaCanonicalContinuationError.rationalContinuationStateCast d q P P' K x rounded]
  exact storedNormGrowth d q xR s z0 G hG2 hs hrounded

#print axioms actualContinuationNormGrowth

end LemmaActualStoredGrowth


namespace LemmaActualStoredGrowth

lemma actualReachedStateNorm
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) :
    let G : ℝ := (2 : ℝ) ^ (1000 * (S+1)^4)
    ∀ i : Fin (T+1), 1 + ‖WithLp.toLp 2 (fun l => ((states i).2 l : ℝ))‖ ≤ G ^ (10 * i.val)
 := by
  classical
  dsimp only
  let G : ℝ := (2 : ℝ) ^ (1000 * (S+1)^4)
  intro i
  refine Fin.induction ?_ (fun j ih => ?_) i
  · have hz : (WithLp.toLp 2 (fun l => ((states 0).2 l : ℝ)) : EuclideanSpace ℝ (Fin d)) = 0 := by
      rw [hstart]
      ext l
      norm_num
    rw [hz,norm_zero]
    norm_num
  · have hs := actualContinuationNormGrowth accuracy bits analytic N d S Q p a v lambda
      objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero
      (states j.castSucc) (states j.succ) (queries j) (hsteps j)
    change 1 + ‖WithLp.toLp 2 (fun l => ((states j.succ).2 l : ℝ))‖ ≤
      G ^ 10 * (1 + ‖WithLp.toLp 2 (fun l => ((states j.castSucc).2 l : ℝ))‖) at hs
    calc
      1 + ‖WithLp.toLp 2 (fun l => ((states j.succ).2 l : ℝ))‖ ≤ _ := hs
      _ ≤ G ^ 10 * G ^ (10 * j.val) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = G ^ (10 * (j.succ).val) := by rw [← pow_add]; congr 1; simp only [Fin.val_succ]; omega

#print axioms actualReachedStateNorm

end LemmaActualStoredGrowth

namespace LemmaActualStateDenominator

lemma actualContinuationDenominator
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (state next : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      state queries (Sum.inl next)) :
    let F := 2 * (p + S + 3) + 16 * (1000 * (S + 1) ^ 4) + 16 * S + 64
    ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (20 * S ^ 2) ∧
      ∀ j, ∃ n : ℤ, next.2 j - state.2 j = (n : ℚ) / ((2 ^ F * E : ℕ) : ℚ) := by
  classical
  dsimp only
  rcases state with ⟨J,x⟩
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q,K,P,chart,branch⟩
  rcases branch with ⟨hq,hqueries,hresult⟩ | ⟨hq,n,active,raw,rounded,
    numerator,approximate,hn,hinj,hactive,hraw,happroximate,hqueries,
    hobjective,hgrid,hround,hprobability,hbranch⟩
  · cases hresult
  rcases hbranch with ⟨hfull,hresult⟩ | ⟨hdeficient,q',K',P',chart',hresult⟩
  · cases hresult
  have hnext := Sum.inl.inj hresult
  rw [hnext]
  obtain ⟨Dk,k,hDk,hDkb,hK,hkb⟩ := LemmaCanonicalChartHeights.canonicalKernelHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  obtain ⟨D0,hD0,hD0b,hP⟩ := LemmaActualProjectorHeight.canonicalProjectorHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  obtain ⟨D1,hD1,hD1b,hP'⟩ := LemmaActualProjectorHeight.canonicalProjectorHeight bits
    N d q' S Q a v _ K' P' hS hd hQ hQb ha hv chart'
  choose p0 hp0 hp0b using hP
  choose p1 hp1 hp1b using hP'
  have hqS : q ≤ S := by rcases chart with ⟨r,rows,pivot,free,hrq,rest⟩; omega
  rcases assembly with ⟨_,incrementDenominator,_⟩
  obtain ⟨E,nvec,he,heb,hnumerators⟩ := incrementDenominator S d q
    (2 * (p + S + 3) + 16 * (1000 * (S + 1) ^ 4) + 16 * S + 64)
    Dk D0 D1 k p0 p1 numerator hS hd hqS hDk hD0 hD1 hDkb hD0b hD1b
  refine ⟨E,he,heb,?_⟩
  intro j
  refine ⟨nvec j,?_⟩
  change (x j + ∑ i, (P j i - P' j i) * (∑ l, K i l * rounded l)) - x j = _
  rw [add_sub_cancel_left]
  simp_rw [hp0,hp1,hK,hgrid]
  exact hnumerators j

#print axioms actualContinuationDenominator

end LemmaActualStateDenominator


namespace LemmaActualStateDenominator

lemma actualPrefixLastStateDenominator
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) :
    let F := 2 * (p + S + 3) + 16 * (1000 * (S + 1) ^ 4) + 16 * S + 64
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (F + 20 * T * S ^ 2) ∧
      ∀ j, ∃ n : ℤ, (states (Fin.last T)).2 j = (n : ℚ) / (D : ℚ) := by
  classical
  let F := 2 * (p + S + 3) + 16 * (1000 * (S + 1) ^ 4) + 16 * S + 64
  have hincrements (i : Fin T) : ∃ E : ℕ, 0 < E ∧ E ≤ 2 ^ (20 * S ^ 2) ∧
      ∀ j, ∃ n : ℤ, (states i.succ).2 j - (states i.castSucc).2 j =
        (n : ℚ) / ((2 ^ F * E : ℕ) : ℚ) :=
    actualContinuationDenominator bits assembly N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hd hQ hQb ha hv (states i.castSucc) (states i.succ) (queries i) (hsteps i)
  choose E hE hEb hcoordinates using hincrements
  choose nums hnums using hcoordinates
  obtain ⟨D,hD,hDb,hsum⟩ := cumulative T d S F E nums hE hEb
  refine ⟨D,hD,hDb,?_⟩
  intro j
  obtain ⟨n,hn⟩ := hsum j
  refine ⟨n,?_⟩
  have hzero : (states 0).2 j = 0 := by rw [hstart]; rfl
  have htel : (∑ i : Fin T, (states i.castSucc).2 j) + (states (Fin.last T)).2 j =
      (states 0).2 j + ∑ i : Fin T, (states i.succ).2 j :=
    (Fin.sum_univ_castSucc (fun i => (states i).2 j)).symm.trans
      (Fin.sum_univ_succ (fun i => (states i).2 j))
  calc
    (states (Fin.last T)).2 j = ∑ i : Fin T, ((states i.succ).2 j - (states i.castSucc).2 j) := by
      rw [Finset.sum_sub_distrib]
      rw [hzero] at htel
      linarith
    _ = ∑ i : Fin T, (nums i j : ℚ) / ((2 ^ F * E i : ℕ) : ℚ) :=
      Finset.sum_congr rfl (fun i _ => hnums i j)
    _ = _ := hn

#print axioms actualPrefixLastStateDenominator

end LemmaActualStateDenominator


namespace LemmaActualStateDenominator

lemma actualEveryStateDenominator
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) :
    let F := 2 * (p + S + 3) + 16 * (1000 * (S + 1) ^ 4) + 16 * S + 64
    ∀ i : Fin (T+1), ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (F + 20 * T * S ^ 2) ∧
      ∀ j, ∃ n : ℤ, (states i).2 j = (n : ℚ) / (D : ℚ) := by
  classical
  dsimp only
  intro i
  let ss : Fin (i.val+1) → Finset (Fin N) × (Fin d → ℚ) := fun j => states ⟨j.val,by omega⟩
  let qq : Fin i.val → List (List Bool) := fun j => queries ⟨j.val,by omega⟩
  have hs0 : ss 0 = (∅,0) := hstart
  have hss (j : Fin i.val) : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (ss j.castSucc) (qq j) (Sum.inl (ss j.succ)) := hsteps ⟨j.val,by omega⟩
  have hlast : ss (Fin.last i.val) = states i := by
    change states ⟨i.val,by omega⟩ = states i
    congr 1
  obtain ⟨D,hD,hDb,hcoords⟩ := actualPrefixLastStateDenominator bits assembly cumulative
    N d S Q p a v lambda objectiveOracle probabilityOracle hS hd hQ hQb ha hv
    i.val ss qq hs0 hss
  refine ⟨D,hD,hDb.trans ?_,?_⟩
  · gcongr
    exact Nat.le_of_lt_succ i.isLt
  · rw [hlast] at hcoords
    exact hcoords

#print axioms actualEveryStateDenominator

end LemmaActualStateDenominator

set_option maxHeartbeats 2000000

namespace LemmaRationalValueHeight

lemma numeratorHeightFromValue (M V D : ℕ) (n : ℤ) (r : ℚ)
    (hD : 0 < D) (hDb : D ≤ 2 ^ M) (hr : r = (n : ℚ) / (D : ℚ))
    (hvalue : abs (r : ℝ) ≤ (2 : ℝ) ^ V) : n.natAbs ≤ 2 ^ (M+V) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hrepr : (r : ℝ) = (n : ℝ) / (D : ℝ) := by exact_mod_cast hr
  have hn : (n : ℝ) = (r : ℝ) * (D : ℝ) := ((eq_div_iff (ne_of_gt hDr)).mp hrepr).symm
  have hbound : abs (n : ℝ) ≤ (2 : ℝ) ^ (M+V) := by
    rw [hn,abs_mul,abs_of_pos hDr]
    calc
      abs (r : ℝ) * (D : ℝ) ≤ (2 : ℝ) ^ V * (2 : ℝ) ^ M :=
        mul_le_mul hvalue (by exact_mod_cast hDb) hDr.le (by positivity)
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hh : abs n ≤ ((2 ^ (M+V) : ℕ) : ℤ) := by exact_mod_cast hbound
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

lemma reducedHeightsFromRepresentation (D : ℕ) (n : ℤ) (r : ℚ)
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

lemma canonicalHeightsFromValue (M V D : ℕ) (n : ℤ) (r : ℚ)
    (hD : 0 < D) (hDb : D ≤ 2 ^ M) (hr : r = (n : ℚ) / (D : ℚ))
    (hvalue : abs (r : ℝ) ≤ (2 : ℝ) ^ V) :
    r.num.natAbs ≤ 2 ^ (M+V) ∧ r.den ≤ 2 ^ M := by
  have hn := numeratorHeightFromValue M V D n r hD hDb hr hvalue
  have hh := reducedHeightsFromRepresentation D n r hD hr
  exact ⟨hh.1.trans hn,hh.2.trans hDb⟩

#print axioms numeratorHeightFromValue
#print axioms reducedHeightsFromRepresentation
#print axioms canonicalHeightsFromValue

end LemmaRationalValueHeight


namespace LemmaActualStoredGrowth

lemma actualReachedStateHeights
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) :
    let B : ℕ := 1000 * (S+1)^4
    let F : ℕ := 2 * (p+S+3) + 16 * B + 16*S + 64
    ∀ (i : Fin (T+1)) (j : Fin d),
      ((states i).2 j).num.natAbs ≤ 2 ^ (F+20*T*S^2+10*T*B) ∧
        ((states i).2 j).den ≤ 2 ^ (F+20*T*S^2)
 := by
  classical
  dsimp only
  let B : ℕ := 1000 * (S+1)^4
  let F : ℕ := 2 * (p+S+3) + 16 * B + 16*S + 64
  let G : ℝ := (2 : ℝ) ^ B
  have hnorm := actualReachedStateNorm accuracy bits analytic N d S Q p a v lambda
    objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero
    T states queries hstart hsteps
  have hdenom := LemmaActualStateDenominator.actualEveryStateDenominator bits assembly cumulative
    N d S Q p a v lambda objectiveOracle probabilityOracle hS hd hQ hQb ha hv
    T states queries hstart hsteps
  intro i j
  obtain ⟨D,hD,hDb,hcoords⟩ := hdenom i
  obtain ⟨n,hr⟩ := hcoords j
  have hiT : i.val ≤ T := Nat.le_of_lt_succ i.isLt
  have hG1 : (1 : ℝ) ≤ G := one_le_pow₀ (by norm_num)
  have hX : ‖WithLp.toLp 2 (fun l => ((states i).2 l : ℝ))‖ ≤ G ^ (10*T) := by
    have hh := hnorm i
    have hpow : G ^ (10*i.val) ≤ G ^ (10*T) := pow_le_pow_right₀ hG1 (by omega)
    have hsmall : ‖WithLp.toLp 2 (fun l => ((states i).2 l : ℝ))‖ ≤ G ^ (10*i.val) := by linarith
    exact hsmall.trans hpow
  have hGpow : G ^ (10*T) = (2 : ℝ) ^ (10*T*B) := by
    dsimp only [G]
    rw [← pow_mul]
    congr 1
    ring
  rw [hGpow] at hX
  have hcoord : abs ((states i).2 j : ℝ) ≤ ‖WithLp.toLp 2 (fun l => ((states i).2 l : ℝ))‖ := by
    let y : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun l => ((states i).2 l : ℝ))
    have hs : (y j)^2 ≤ ‖y‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun l _ => sq_nonneg (y l)) (Finset.mem_univ j)
    change abs (y j) ≤ ‖y‖
    nlinarith [norm_nonneg y, abs_nonneg (y j), sq_abs (y j)]
  exact LemmaRationalValueHeight.canonicalHeightsFromValue (F+20*T*S^2) (10*T*B)
    D n ((states i).2 j) hD hDb hr (hcoord.trans hX)

#print axioms actualReachedStateHeights

end LemmaActualStoredGrowth


namespace LemmaQueryDataHeights

lemma coordinateNormBound (q : ℕ) (z : EuclideanSpace ℝ (Fin q)) (k : Fin q) : abs (z k) ≤ ‖z‖ := by
  have hs : (z k)^2 ≤ ‖z‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ k)
  nlinarith [norm_nonneg z,abs_nonneg (z k),sq_abs (z k)]

lemma canonicalQueryDataHeights
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d q n S Q p precision Dstate : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ) (J : Finset (Fin N)) (x : Fin d → ℚ)
    (K : Matrix (Fin d) (Fin q) ℚ) (P : Matrix (Fin d) (Fin d) ℚ)
    (active : Fin n → Fin N) (raw rounded : Fin q → ℚ) (gridNum : Fin q → ℤ)
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2^S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2^(3*S))
    (hv : ∀ i j, v i j = (a i j : ℚ)/(Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2^S ∧ (lambda i).den ≤ 2^S)
    (chart : Conway.Shared.convexCanonicalNormalChart N d q v J K P)
    (hq : 0 < q) (hn : 0 < n) (hinj : Function.Injective active)
    (hactive : ∀ i, (∃ j, active j = i) ↔ (fun k => ∑ l, v i l*K l k) ≠ 0)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ)))))) :
    let B : ℕ := 1000*(S+1)^4
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    let M : ℕ := F+20*S^3
    let U : ℕ := 2*F+(10*S+20)*B+100*(S+1)^3+100
    let G : ℝ := (2 : ℝ)^B
    let h : Fin n → Fin q → ℚ := fun i k => ∑ l, v (active i) l*K l k
    let shift : Fin n → ℚ := fun i => ∑ l, v (active i) l*x l
    0 < Dstate → Dstate ≤ 2^M →
    (∀ j, ∃ num : ℤ, x j = (num : ℚ)/(Dstate : ℚ)) →
    1+‖WithLp.toLp 2 (fun j => (x j : ℝ))‖ ≤ G^(10*S) →
    (∀ z : Fin q → ℝ, Conway.Shared.convexShiftedObjective n q h (fun i => lambda (active i)) shift
      (fun k => (raw k : ℝ)) ≤ Conway.Shared.convexShiftedObjective n q h (fun i => lambda (active i)) shift z+
        1/(2 : ℝ)^precision) →
    (∀ k, rounded k = (gridNum k : ℚ)/(2 : ℚ)^F) →
    (∀ k, abs (rounded k-raw k) ≤ 1/(2 : ℚ)^F) →
    (∀ i k, (h i k).num.natAbs ≤ 2^U ∧ (h i k).den ≤ 2^U) ∧
    (∀ i, (lambda (active i)).num.natAbs ≤ 2^U ∧ (lambda (active i)).den ≤ 2^U) ∧
    (∀ i, (shift i).num.natAbs ≤ 2^U ∧ (shift i).den ≤ 2^U) ∧
    (∀ k, (rounded k).num.natAbs ≤ 2^U ∧ (rounded k).den ≤ 2^U) := by
  classical
  dsimp only
  intro hD hDb hstateRep hstateNorm hobjective hgrid hround
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let M : ℕ := F+20*S^3
  let V : ℕ := 10*S*B
  let U : ℕ := 2*F+(10*S+20)*B+100*(S+1)^3+100
  let G : ℝ := (2 : ℝ)^B
  let xR : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (x j : ℝ))
  have hS2C : S^2 ≤ (S+1)^3 := (Nat.pow_le_pow_left (Nat.le_succ S) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have hS3C : S^3 ≤ (S+1)^3 := Nat.pow_le_pow_left (Nat.le_succ S) 3
  have hS1C : S ≤ (S+1)^3 := by
    have hh : S+1 ≤ (S+1)^3 := by
      simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0 < S+1) (by decide : 1 ≤ 3))
    omega
  have hSU : S ≤ U := by dsimp only [U,F]; omega
  have h6SU : 6*S^2 ≤ U := by dsimp only [U]; omega
  have hshiftU : 4*S+(M+V) ≤ U := by
    have hm : (10*S+20)*B = 10*S*B+20*B := by ring
    dsimp only [U,M,V]
    rw [hm]
    omega
  have hroundU : F+((10*S+2)*B+3) ≤ U := by
    have h2 : (10*S+2)*B = 10*S*B+2*B := by ring
    have h20 : (10*S+20)*B = 10*S*B+20*B := by ring
    dsimp only [U]
    rw [h2,h20]
    omega
  have hpow : G^(10*S) = (2 : ℝ)^V := by dsimp only [G,V]; rw [← pow_mul]; congr 1; ring
  have hvalue (j : Fin d) : abs (x j : ℝ) ≤ (2 : ℝ)^V := by
    have hh := (coordinateNormBound d xR j).trans (show ‖xR‖ ≤ G^(10*S) by linarith)
    rw [hpow] at hh
    exact hh
  choose stateNum hstateEq using hstateRep
  have hstateNum (j : Fin d) : (stateNum j).natAbs ≤ 2^(M+V) :=
    LemmaRationalValueHeight.numeratorHeightFromValue M V Dstate (stateNum j) (x j) hD hDb (hstateEq j) (hvalue j)
  rcases bits.2 with ⟨_,_,dotHeight,_⟩
  obtain ⟨shiftNum,hshiftEq,hshiftNum,hshiftDen⟩ := dotHeight N d S (M+V) M Q Dstate a stateNum
    hQ hD hQb hDb ha hstateNum
  have hshiftRep (i : Fin n) : (∑ l, v (active i) l*x l) =
      (shiftNum (active i) : ℚ)/((Q*Dstate : ℕ) : ℚ) := by
    simp_rw [hv,hstateEq]
    exact hshiftEq (active i)
  have hshiftNumBound (i : Fin n) : (shiftNum (active i)).natAbs ≤ 2^(4*S+(M+V)) := by
    calc
      _ ≤ d*2^(3*S+(M+V)) := hshiftNum (active i)
      _ ≤ 2^S*2^(3*S+(M+V)) := Nat.mul_le_mul_right _ (hd.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := S))))
      _ = _ := by rw [← pow_add]; congr 1; omega
  obtain ⟨E,hE,hEb,hfeatures⟩ := LemmaCanonicalChartHeights.canonicalFeatureHeight bits
    N d q S Q a v J K P hS hd hQ hQb ha hv chart
  have hraw := LemmaCanonicalQueryRadius.canonicalRawObjectiveRadius accuracy bits analytic
    N d q n S Q precision a v lambda J x K P active raw hS hN hd hQ hQb ha hv hlambda hlambdabits
    chart hq hn hinj hactive hzero hobjective
  have hG1 : (1 : ℝ) ≤ G := one_le_pow₀ (by norm_num)
  have hR1 : (1 : ℝ) ≤ 4*G^2*(1+‖xR‖) := by
    have hh := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hG1
    nlinarith [norm_nonneg xR]
  have hqS : q ≤ S := by rcases chart with ⟨r,rows,pivot,free,hrq,rest⟩; omega
  have hrounded := LemmaActualStoredGrowth.roundedQueryRadius q S F raw rounded
    (4*G^2*(1+‖xR‖)) hqS (by dsimp only [F]; omega) hR1 hraw hround
  have hroundedValue : ‖WithLp.toLp 2 (fun k => (rounded k : ℝ))‖ ≤ (2 : ℝ)^((10*S+2)*B+3) := by
    calc
      _ ≤ 8*G^2*(1+‖xR‖) := by convert hrounded using 1 <;> ring
      _ ≤ 8*G^2*G^(10*S) := mul_le_mul_of_nonneg_left hstateNorm (by positivity)
      _ = _ := by
        dsimp only [G]
        have h8 : (8 : ℝ) = (2 : ℝ)^3 := by norm_num
        rw [h8,← pow_mul,← pow_mul,← pow_add,← pow_add]
        congr 1
        ring
  refine ⟨?_,?_,?_,?_⟩
  · intro i k
    obtain ⟨num,hnum,hEq⟩ := hfeatures (active i) k
    have hh := LemmaRationalValueHeight.reducedHeightsFromRepresentation E num _ hE hEq
    exact ⟨(hh.1.trans hnum).trans (Nat.pow_le_pow_right (by decide) h6SU),
      (hh.2.trans hEb).trans (Nat.pow_le_pow_right (by decide) h6SU)⟩
  · intro i
    exact ⟨(hlambdabits (active i)).1.trans (Nat.pow_le_pow_right (by decide) hSU),
      (hlambdabits (active i)).2.trans (Nat.pow_le_pow_right (by decide) hSU)⟩
  · intro i
    have hh := LemmaRationalValueHeight.reducedHeightsFromRepresentation (Q*Dstate) (shiftNum (active i)) _
      (Nat.mul_pos hQ hD) (hshiftRep i)
    exact ⟨(hh.1.trans (hshiftNumBound i)).trans (Nat.pow_le_pow_right (by decide) hshiftU),
      (hh.2.trans hshiftDen).trans (Nat.pow_le_pow_right (by decide) (by omega : S+M ≤ U))⟩
  · intro k
    have hrep : rounded k = (gridNum k : ℚ)/((2^F : ℕ) : ℚ) := by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hgrid k
    have hval := (coordinateNormBound q (WithLp.toLp 2 (fun k => (rounded k : ℝ))) k).trans hroundedValue
    have hh := LemmaRationalValueHeight.canonicalHeightsFromValue F ((10*S+2)*B+3) (2^F) (gridNum k)
      (rounded k) (by positivity) le_rfl hrep hval
    exact ⟨hh.1.trans (Nat.pow_le_pow_right (by decide) hroundU),
      hh.2.trans (Nat.pow_le_pow_right (by decide) (by omega : F ≤ U))⟩

#print axioms coordinateNormBound
#print axioms canonicalQueryDataHeights

end LemmaQueryDataHeights

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaStateCodec

lemma rectangularPayloadLength (N d : ℕ) (v : Fin N → Fin d → ℚ) :
    ((List.finRange N).flatMap (fun i => (List.finRange d).map (v i))).length = N*d := by
  simp

lemma stateWordLengthFromHeights
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d p S H : ℕ) (v : Fin N → Fin d → ℚ) (x : Fin d → ℚ)
    (prior : Fin N → ℚ) (J : Finset (Fin N))
    (hN : N ≤ S) (hd : d ≤ S) (hS : S ≤ H) (hp : p ≤ H)
    (hv : ∀ i j, (v i j).num.natAbs ≤ 2 ^ H ∧ (v i j).den ≤ 2 ^ H)
    (hprior : ∀ i, (prior i).num.natAbs ≤ 2 ^ H ∧ (prior i).den ≤ 2 ^ H)
    (hx : ∀ j, (x j).num.natAbs ≤ 2 ^ H ∧ (x j).den ≤ 2 ^ H) :
    (Conway.Shared.convexBinaryCodec ([N,d,p] ++ J.toList.map (fun i => i.val)) []
      ((List.finRange N).flatMap (fun i => (List.finRange d).map (v i)) ++
        List.ofFn prior ++ List.ofFn x)).length ≤
      (3 * (10 * (S+1)^2) + 3) * (4*H+10) := by
  classical
  rcases analytic with ⟨_,codec,_⟩
  apply codec (10*(S+1)^2) H
  · have hJ : J.card ≤ N := by simpa using Finset.card_le_univ J
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,Finset.length_toList]
    nlinarith
  · simp
  · simp only [List.length_append, rectangularPayloadLength, List.length_ofFn]
    nlinarith
  · intro n hn
    have hpow : H ≤ 2 ^ H := Nat.le_of_lt (Nat.lt_two_pow_self (n := H))
    rcases List.mem_append.mp hn with hn | hn
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl | rfl
      · exact hN.trans (hS.trans hpow)
      · exact hd.trans (hS.trans hpow)
      · exact hp.trans hpow
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
      exact (Nat.le_of_lt i.isLt).trans (hN.trans (hS.trans hpow))
  · intro n hn
    simp at hn
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      exact hv i j
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact hprior i
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      exact hx j

lemma stateLengthPolynomialEnvelope
    (bits : Conway.Targets.convexOriginalInputBitBounds) (S p : ℕ) (hS : 2 ≤ S) :
    let B : ℕ := 1000*(S+1)^4
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    let H : ℕ := F+20*S^3+10*S*B
    (3*(10*(S+1)^2)+3)*(4*H+10) ≤ 10^15*(S+p+2)^12 := by
  dsimp only
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let H : ℕ := F+20*S^3+10*S*B
  let U : ℕ := F+(10*S+2)*B+40*(S+1)^3+10
  have hsquare : 1 ≤ (S+1)^2 := by nlinarith
  have hfirst : 3*(10*(S+1)^2)+3 ≤ 40*(S+1)^2 := by omega
  have hSU : H+3 ≤ U := by dsimp only [H,U]; nlinarith
  have hsecond : 4*H+10 ≤ 4*U := by omega
  have hfactor : 160*(S+1)^2 ≤ 100*(S+1)^4 := by nlinarith [sq_nonneg ((S:ℤ)+1)]
  have hlocal : (3*(10*(S+1)^2)+3)*(4*H+10) ≤ 100*(S+1)^4*U := by
    calc
      _ ≤ (40*(S+1)^2)*(4*U) := Nat.mul_le_mul hfirst hsecond
      _ = (160*(S+1)^2)*U := by ring
      _ ≤ _ := Nat.mul_le_mul_right U hfactor
  rcases bits.2 with ⟨_,_,_,_,_,_,_,_,uniform,_⟩
  have hpoly := uniform S (p+S+3) hS
  have hscale : S+(p+S+3)+2 ≤ 3*(S+p+2) := by omega
  calc
    _ ≤ 100*(S+1)^4*U := hlocal
    _ ≤ 10^9*(S+(p+S+3)+2)^12 := hpoly
    _ ≤ 10^9*(3*(S+p+2))^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hscale 12)
    _ ≤ 10^15*(S+p+2)^12 := by rw [mul_pow]; norm_num; omega

#print axioms rectangularPayloadLength
#print axioms stateWordLengthFromHeights
#print axioms stateLengthPolynomialEnvelope

end LemmaStateCodec


namespace LemmaQueryCodec

lemma queryWordLengthFromHeights
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (n q precision S H : ℕ) (h : Fin n → Fin q → ℚ)
    (weights shift : Fin n → ℚ) (extra : List ℚ)
    (hn : n ≤ S) (hq : q ≤ S) (hS : S ≤ H) (hp : precision ≤ H)
    (hext : extra.length ≤ S)
    (hh : ∀ i k, (h i k).num.natAbs ≤ 2^H ∧ (h i k).den ≤ 2^H)
    (hw : ∀ i, (weights i).num.natAbs ≤ 2^H ∧ (weights i).den ≤ 2^H)
    (hs : ∀ i, (shift i).num.natAbs ≤ 2^H ∧ (shift i).den ≤ 2^H)
    (he : ∀ r ∈ extra, r.num.natAbs ≤ 2^H ∧ r.den ≤ 2^H) :
    (Conway.Shared.convexBinaryCodec [n,q,precision] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn weights ++ List.ofFn shift ++ extra)).length ≤
      (3*(10*(S+1)^2)+3)*(4*H+10) := by
  rcases analytic with ⟨_,codec,_⟩
  apply codec (10*(S+1)^2) H
  · simp
    nlinarith
  · simp
  · simp only [List.length_append,LemmaStateCodec.rectangularPayloadLength,List.length_ofFn]
    nlinarith
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    have hpow := Nat.le_of_lt (Nat.lt_two_pow_self (n := H))
    rcases hk with rfl | rfl | rfl
    · exact hn.trans (hS.trans hpow)
    · exact hq.trans (hS.trans hpow)
    · exact hp.trans hpow
  · intro k hk
    simp at hk
  · intro r hr
    simp only [List.mem_append] at hr
    rcases hr with ((hr | hr) | hr) | hr
    · obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
      exact hh i k
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact hw i
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
      exact hs i
    · exact he r hr

lemma enlargedHeightPolynomialEnvelope (S p : ℕ) :
    let B : ℕ := 1000*(S+1)^4
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    let H : ℕ := 2*F+(10*S+20)*B+100*(S+1)^3+100
    (3*(10*(S+1)^2)+3)*(4*H+10) ≤ 10^15*(S+p+2)^12 := by
  dsimp only
  let P := S+p+2
  let H := 2*(2*(p+S+3)+16*(1000*(S+1)^4)+16*S+64)+
    (10*S+20)*(1000*(S+1)^4)+100*(S+1)^3+100
  have hP : 1 ≤ P := by dsimp only [P]; omega
  have hS : S ≤ P := by dsimp only [P]; omega
  have hS1 : S+1 ≤ P := by dsimp only [P]; omega
  have hp : p ≤ P := by dsimp only [P]; omega
  have hH : H ≤ 10000*P^5+52000*P^4+100*P^3+40*P+240 := by
    calc
      H ≤ 2*(2*(P+P+3)+16*(1000*P^4)+16*P+64)+
        (10*P+20)*(1000*P^4)+100*P^3+100 := by dsimp only [H]; gcongr
      _ = _ := by ring
  have h5 : H ≤ 62380*P^5 := by
    have h45 := Nat.pow_le_pow_right hP (by decide : 4 ≤ 5)
    have h35 := Nat.pow_le_pow_right hP (by decide : 3 ≤ 5)
    have h15 : P ≤ P^5 := by simpa only [pow_one] using Nat.pow_le_pow_right hP (by decide : 1 ≤ 5)
    have h05 : 1 ≤ P^5 := one_le_pow₀ hP
    nlinarith
  have hK : 3*(10*(S+1)^2)+3 ≤ 33*P^2 := by
    have hh := Nat.pow_le_pow_left hS1 2
    have h1 : 1 ≤ P^2 := one_le_pow₀ hP
    nlinarith
  have h4 : 4*H+10 ≤ 249530*P^5 := by nlinarith [one_le_pow₀ hP (n := 5)]
  calc
    _ ≤ (33*P^2)*(249530*P^5) := Nat.mul_le_mul hK h4
    _ = 8234490*P^7 := by ring
    _ ≤ 8234490*P^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP (by decide : 7 ≤ 12))
    _ ≤ 10^15*P^12 := by omega

#print axioms queryWordLengthFromHeights
#print axioms enlargedHeightPolynomialEnvelope

end LemmaQueryCodec


namespace LemmaActualQueryWords

lemma actualStageQueryWordLength
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d S Q p Dstate : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ)) (queries : List (List Bool))
    (result : Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle state queries result) :
    let B : ℕ := 1000*(S+1)^4
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    let M : ℕ := F+20*S^3
    let G : ℝ := (2 : ℝ)^B
    0 < Dstate → Dstate ≤ 2^M →
    (∀ j, ∃ num : ℤ, state.2 j = (num : ℚ)/(Dstate : ℚ)) →
    1+‖WithLp.toLp 2 (fun j => (state.2 j : ℝ))‖ ≤ G^(10*S) →
    queries.length ≤ 2 ∧ ∀ word ∈ queries, word.length ≤ 10^15*(S+p+2)^12
 := by
  classical
  dsimp only
  intro hD hDb hRep hNorm
  rcases state with ⟨J,x⟩
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q,K,P,chart,branch⟩
  rcases branch with ⟨hq,hqueries,hresult⟩ | ⟨hq,n,active,raw,rounded,
    numerator,approximate,hn,hinj,hactive,hraw,happroximate,hqueries,
    hobjective,hgrid,hround,hprobability,hbranch⟩
  · rw [hqueries]
    simp
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let U : ℕ := 2*F+(10*S+20)*B+100*(S+1)^3+100
  let h : Fin n → Fin q → ℚ := fun i k => ∑ l, v (active i) l*K l k
  let shift : Fin n → ℚ := fun i => ∑ l, v (active i) l*x l
  have hdata := LemmaQueryDataHeights.canonicalQueryDataHeights accuracy bits analytic
    N d q n S Q p (2*(p+S+3)+8*B+4*S+32) Dstate a v lambda J x K P active raw rounded numerator
    hS hN hd hQ hQb ha hv hlambda hlambdabits chart hq hn hinj hactive hzero
    hD hDb hRep hNorm hobjective hgrid hround
  have hnS : n ≤ S := (by simpa using Fintype.card_le_of_injective active hinj : n ≤ N).trans hN
  have hqS : q ≤ S := by rcases chart with ⟨r,rows,pivot,free,hrq,rest⟩; omega
  have hSU : S ≤ U := by dsimp only [U,F]; omega
  have hobj : (Conway.Shared.convexBinaryCodec [n,q,2*(p+S+3)+8*B+4*S+32] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn (fun i => lambda (active i)) ++ List.ofFn shift)).length ≤
      (3*(10*(S+1)^2)+3)*(4*U+10) := by
    have hh := LemmaQueryCodec.queryWordLengthFromHeights analytic n q (2*(p+S+3)+8*B+4*S+32) S U h
      (fun i => lambda (active i)) shift [] hnS hqS hSU (by dsimp only [U,F]; omega)
      (by simp) hdata.1 hdata.2.1 hdata.2.2.1 (by simp)
    simpa only [List.append_nil] using hh
  have heval : (Conway.Shared.convexBinaryCodec [n,q,2*B+S+8] []
      ((List.finRange n).flatMap (fun i => (List.finRange q).map (h i)) ++
        List.ofFn (fun i => lambda (active i)) ++ List.ofFn shift ++ List.ofFn rounded)).length ≤
      (3*(10*(S+1)^2)+3)*(4*U+10) := by
    apply LemmaQueryCodec.queryWordLengthFromHeights analytic n q (2*B+S+8) S U h
      (fun i => lambda (active i)) shift (List.ofFn rounded) hnS hqS hSU (by dsimp only [U,F]; omega)
      (by simpa using hqS) hdata.1 hdata.2.1 hdata.2.2.1
    intro r hr
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
    exact hdata.2.2.2 k
  have hpoly := LemmaQueryCodec.enlargedHeightPolynomialEnvelope S p
  refine ⟨?_,?_⟩
  · rw [hqueries]
    simp
  · intro word hword
    rw [hqueries] at hword
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hword
    rcases hword with rfl | rfl
    · exact hobj.trans hpoly
    · exact heval.trans hpoly

#print axioms actualStageQueryWordLength

end LemmaActualQueryWords


namespace LemmaActualQueryWords

lemma actualReachedQueryWordLength
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) (hTS : T ≤ S) :
    ∀ (i : Fin (T+1)) (words : List (List Bool))
        (result : Sum (Finset (Fin N) × (Fin d → ℚ)) (Fin d → ℚ)),
      Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle (states i) words result →
      words.length ≤ 2 ∧ ∀ word ∈ words, word.length ≤ 10^15*(S+p+2)^12
 := by
  classical
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let G : ℝ := (2 : ℝ)^B
  have hnorm := LemmaActualStoredGrowth.actualReachedStateNorm accuracy bits analytic N d S Q p a v lambda
    objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero T states queries hstart hsteps
  have hdenom := LemmaActualStateDenominator.actualEveryStateDenominator bits assembly cumulative
    N d S Q p a v lambda objectiveOracle probabilityOracle hS hd hQ hQb ha hv
    T states queries hstart hsteps
  intro i words result step
  obtain ⟨D,hD,hDb,hRep⟩ := hdenom i
  have hDb' : D ≤ 2^(F+20*S^3) := by
    have hh : 20*T*S^2 ≤ 20*S*S^2 := by gcongr
    have hExp : F+20*T*S^2 ≤ F+20*S^3 := by nlinarith
    exact hDb.trans (Nat.pow_le_pow_right (by decide) hExp)
  have hNorm : 1+‖WithLp.toLp 2 (fun j => ((states i).2 j : ℝ))‖ ≤ G^(10*S) := by
    have hi : i.val ≤ S := (Nat.le_of_lt_succ i.isLt).trans hTS
    exact (hnorm i).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ G) (by omega))
  exact LemmaActualQueryWords.actualStageQueryWordLength accuracy bits analytic N d S Q p D a v lambda
    objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero
    (states i) words result step hD hDb' hRep hNorm

#print axioms actualReachedQueryWordLength

lemma continuedStageQueryLength (N d S p : ℕ) (v : Fin N → Fin d → ℚ) (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (state next : Finset (Fin N) × (Fin d → ℚ)) (words : List (List Bool))
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle state words (Sum.inl next)) :
    words.length = 2 := by
  rcases step with ⟨q,K,P,chart,branch⟩
  rcases branch with ⟨hq,hwords,hresult⟩ | ⟨hq,n,active,raw,rounded,
    numerator,approximate,hn,hinj,hactive,hraw,happroximate,hwords,
    hobjective,hgrid,hround,hprobability,hbranch⟩
  · cases hresult
  · rw [hwords]
    rfl

#print axioms continuedStageQueryLength

end LemmaActualQueryWords


namespace LemmaVectorCodec

lemma vectorWordLengthFromHeights
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (d S H : ℕ) (v : Fin d → ℚ) (hd : d ≤ S) (hS : S ≤ H)
    (hv : ∀ i, (v i).num.natAbs ≤ 2^H ∧ (v i).den ≤ 2^H) :
    (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn v)).length ≤
      (3*(10*(S+1)^2)+3)*(4*H+10) := by
  rcases analytic with ⟨_,codec,_⟩
  apply codec (10*(S+1)^2) H
  · simp
    nlinarith
  · simp
  · simp only [List.length_ofFn]
    nlinarith
  · intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    subst n
    exact hd.trans (hS.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := H))))
  · intro n hn
    simp at hn
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hv i

#print axioms vectorWordLengthFromHeights

end LemmaVectorCodec

set_option maxHeartbeats 2000000
open scoped BigOperators

namespace LemmaTerminalDenominator

lemma normalGridRepresentation (d q F Dk : ℕ)
    (K : Matrix (Fin d) (Fin q) ℚ) (kernel : Fin d → Fin q → ℤ)
    (rounded : Fin q → ℚ) (grid : Fin q → ℤ)
    (hK : ∀ i k, K i k = (kernel i k : ℚ)/(Dk : ℚ))
    (hgrid : ∀ k, rounded k = (grid k : ℚ)/(2 : ℚ)^F) :
    ∀ i, (∑ k, K i k*rounded k) =
      ((∑ k, kernel i k*grid k : ℤ) : ℚ)/((Dk*2^F : ℕ) : ℚ) := by
  intro i
  simp only [hK,hgrid,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sum,Int.cast_mul]
  simp_rw [div_mul_div_comm]
  rw [Finset.sum_div]

lemma terminalSumRepresentation (d q F Dstate Dk : ℕ)
    (x : Fin d → ℚ) (stateNum : Fin d → ℤ)
    (K : Matrix (Fin d) (Fin q) ℚ) (kernel : Fin d → Fin q → ℤ)
    (rounded : Fin q → ℚ) (grid : Fin q → ℤ)
    (hD : 0 < Dstate) (hkD : 0 < Dk)
    (hx : ∀ i, x i = (stateNum i : ℚ)/(Dstate : ℚ))
    (hK : ∀ i k, K i k = (kernel i k : ℚ)/(Dk : ℚ))
    (hgrid : ∀ k, rounded k = (grid k : ℚ)/(2 : ℚ)^F) :
    ∃ nums : Fin d → ℤ, ∀ i, x i + (∑ k, K i k*rounded k) =
      (nums i : ℚ)/((Dstate*(Dk*2^F) : ℕ) : ℚ) := by
  refine ⟨fun i => stateNum i*(Dk*2^F : ℕ)+ (∑ k, kernel i k*grid k)*Dstate,?_⟩
  intro i
  rw [hx,normalGridRepresentation d q F Dk K kernel rounded grid hK hgrid i]
  have hs : (Dstate : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hD)
  have hk : (Dk : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hkD)
  push_cast
  field_simp

lemma terminalDenominatorBound (F M K Dstate Dk : ℕ)
    (hD : Dstate ≤ 2^M) (hK : Dk ≤ 2^K) :
    Dstate*(Dk*2^F) ≤ 2^(M+K+F) := by
  calc
    _ ≤ 2^M*(2^K*2^F) := Nat.mul_le_mul hD (Nat.mul_le_mul_right _ hK)
    _ = _ := by rw [← pow_add,← pow_add]; congr 1; omega

#print axioms normalGridRepresentation
#print axioms terminalSumRepresentation
#print axioms terminalDenominatorBound

end LemmaTerminalDenominator


namespace LemmaTerminalWords

lemma terminalWordFromRepresentationAndValue
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (S p d q Dstate Dk : ℕ) (x : Fin d → ℚ) (stateNum : Fin d → ℤ)
    (K : Matrix (Fin d) (Fin q) ℚ) (kernel : Fin d → Fin q → ℤ)
    (rounded : Fin q → ℚ) (grid : Fin q → ℤ) (hd : d ≤ S)
    (hD : 0 < Dstate) (hkD : 0 < Dk)
    (hx : ∀ i, x i = (stateNum i : ℚ)/(Dstate : ℚ))
    (hK : ∀ i k, K i k = (kernel i k : ℚ)/(Dk : ℚ)) :
    let B : ℕ := 1000*(S+1)^4
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    Dstate ≤ 2^(F+20*S^3) → Dk ≤ 2^(4*S^2) →
    (∀ k, rounded k = (grid k : ℚ)/(2 : ℚ)^F) →
    ‖WithLp.toLp 2 (fun i => ((x i + ∑ k, K i k*rounded k : ℚ) : ℝ))‖ ≤
      (2 : ℝ)^((10*S+10)*B) →
    (Conway.Shared.convexBinaryCodec [d] []
      (List.ofFn (fun i => x i + ∑ k, K i k*rounded k))).length ≤ 10^15*(S+p+2)^12 := by
  classical
  dsimp only
  intro hDb hkDb hgrid hvalue
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let M : ℕ := 2*F+20*S^3+4*S^2
  let V : ℕ := (10*S+10)*B
  let U : ℕ := 2*F+(10*S+20)*B+100*(S+1)^3+100
  let D := Dstate*(Dk*2^F)
  have hDpos : 0 < D := Nat.mul_pos hD (Nat.mul_pos hkD (by positivity))
  have hDcap : D ≤ 2^M := by
    have hh := LemmaTerminalDenominator.terminalDenominatorBound F (F+20*S^3) (4*S^2) Dstate Dk hDb hkDb
    convert hh using 1 <;> dsimp only [M] <;> congr 1 <;> ring
  obtain ⟨nums,hrep⟩ := LemmaTerminalDenominator.terminalSumRepresentation d q F Dstate Dk
    x stateNum K kernel rounded grid hD hkD hx hK hgrid
  have hS2C : S^2 ≤ (S+1)^3 := (Nat.pow_le_pow_left (Nat.le_succ S) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3))
  have hS3C : S^3 ≤ (S+1)^3 := Nat.pow_le_pow_left (Nat.le_succ S) 3
  have hcap : M+V ≤ U := by
    have hm10 : (10*S+10)*B = 10*S*B+10*B := by ring
    have hm20 : (10*S+20)*B = 10*S*B+20*B := by ring
    dsimp only [M,V,U]
    rw [hm10,hm20]
    omega
  have hSU : S ≤ U := by dsimp only [U,F]; omega
  have hcoords (i : Fin d) :
      (x i+∑ k,K i k*rounded k).num.natAbs ≤ 2^U ∧
        (x i+∑ k,K i k*rounded k).den ≤ 2^U := by
    have hv := (LemmaQueryDataHeights.coordinateNormBound d
      (WithLp.toLp 2 (fun i => ((x i+∑ k,K i k*rounded k : ℚ) : ℝ))) i).trans hvalue
    have hh := LemmaRationalValueHeight.canonicalHeightsFromValue M V D (nums i)
      (x i+∑ k,K i k*rounded k) hDpos hDcap (hrep i) hv
    exact ⟨hh.1.trans (Nat.pow_le_pow_right (by decide) hcap),
      hh.2.trans (Nat.pow_le_pow_right (by decide) (by omega : M ≤ U))⟩
  exact (LemmaVectorCodec.vectorWordLengthFromHeights analytic d S U
    (fun i => x i+∑ k,K i k*rounded k) hd hSU hcoords).trans
      (LemmaQueryCodec.enlargedHeightPolynomialEnvelope S p)

#print axioms terminalWordFromRepresentationAndValue

end LemmaTerminalWords


namespace LemmaActualTerminalWords

lemma actualTerminalWordAtState
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (N d S Q p Dstate : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (state : Finset (Fin N) × (Fin d → ℚ)) (words : List (List Bool)) (terminal : Fin d → ℚ)
    (step : Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle state words (Sum.inr terminal)) :
    let B : ℕ := 1000*(S+1)^4
    let F : ℕ := 2*(p+S+3)+16*B+16*S+64
    let M : ℕ := F+20*S^3
    let G : ℝ := (2 : ℝ)^B
    0 < Dstate → Dstate ≤ 2^M →
    (∀ j, ∃ num : ℤ, state.2 j = (num : ℚ)/(Dstate : ℚ)) →
    1+‖WithLp.toLp 2 (fun j => (state.2 j : ℝ))‖ ≤ G^(10*S) →
    (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ 10^15*(S+p+2)^12
 := by
  classical
  dsimp only
  intro hD hDb hRep hNorm
  rcases state with ⟨J,x⟩
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let G : ℝ := (2 : ℝ)^B
  let xR : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => (x j : ℝ))
  choose stateNum hstateEq using hRep
  have hG1 : (1 : ℝ) ≤ G := one_le_pow₀ (by norm_num)
  have hG2 : (2 : ℝ) ≤ G := by
    have he : 1 ≤ B := by
      dsimp only [B]
      have hh : 0 < 1000*(S+1)^4 := by positivity
      omega
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he)
  have hG0 : (0 : ℝ) ≤ G := by linarith
  have hpower : G^(10*S+10) = (2 : ℝ)^((10*S+10)*B) := by
    dsimp only [G]
    rw [← pow_mul]
    congr 1
    ring
  dsimp only [Conway.Shared.convexRecursiveStage] at step
  rcases step with ⟨q,K,P,chart,branch⟩
  rcases branch with ⟨hq,hqueries,hresult⟩ | ⟨hq,n,active,raw,rounded,
    numerator,approximate,hn,hinj,hactive,hraw,happroximate,hqueries,
    hobjective,hgrid,hround,hprobability,hbranch⟩
  · subst q
    rw [Sum.inr.inj hresult]
    have hvalue : ‖xR‖ ≤ (2 : ℝ)^((10*S+10)*B) := by
      have hh : ‖xR‖ ≤ G^(10*S) := by linarith
      rw [← hpower]
      exact hh.trans (pow_le_pow_right₀ hG1 (by omega))
    have hh := LemmaTerminalWords.terminalWordFromRepresentationAndValue analytic S p d 0 Dstate 1
      x stateNum K (fun _ k => Fin.elim0 k) (fun k => Fin.elim0 k) (fun k => Fin.elim0 k) hd hD
      (by decide) hstateEq (fun _ k => Fin.elim0 k) hDb (one_le_pow₀ (by decide))
      (fun k => Fin.elim0 k) (by simpa using hvalue)
    simpa using hh
  rcases hbranch with ⟨hfull,hresult⟩ | ⟨hdeficient,q',K',P',chart',hresult⟩
  · rw [Sum.inr.inj hresult]
    let z0 : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun k => (rounded k : ℝ))
    let L := LemmaCanonicalKernelNorm.kernelMap d q (fun l k => (K l k : ℝ))
    let y := L (fun k => z0 k)
    have hqS : q ≤ S := by rcases chart with ⟨r,rows,pivot,free,hrq,rest⟩; omega
    have hrawR := LemmaCanonicalQueryRadius.canonicalRawObjectiveRadius accuracy bits analytic
      N d q n S Q (2*(p+S+3)+8*B+4*S+32) a v lambda J x K P active raw
      hS hN hd hQ hQb ha hv hlambda hlambdabits chart hq hn hinj hactive hzero hobjective
    have hR1 : (1 : ℝ) ≤ 4*G^2*(1+‖xR‖) := by
      have hg := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hG1
      nlinarith [norm_nonneg xR]
    have hrounded := LemmaActualStoredGrowth.roundedQueryRadius q S F raw rounded
      (4*G^2*(1+‖xR‖)) hqS (by dsimp only [F]; omega) hR1 hrawR hround
    have hL : ‖L‖ ≤ G := by
      have hh := LemmaCanonicalKernelNorm.canonicalKernelMapNorm bits N d q S Q a v J K P
        hS hd hQ hQb ha hv chart
      have h23 : S^2 ≤ S^3 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 3)
      exact hh.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 6*S^2 ≤ 40*S^3)).trans
        (LemmaRecursiveErrorBudget.recoveryFitsGeometryBudget S hS))
    have hy : ‖y‖ ≤ G*‖z0‖ := (L.le_opNorm (fun k => z0 k)).trans
      (mul_le_mul hL (LemmaFullRankTerminal.euclideanControlsCoordinateSupNorm q z0) (norm_nonneg _) hG0)
    have hGrowth := LemmaActualStoredGrowth.storedNormGrowth d q xR y z0 G hG2 hy hrounded
    have hcast : WithLp.toLp 2 (fun i => ((x i+∑ k,K i k*rounded k : ℚ) : ℝ)) = xR+y := by
      ext i
      change ((x i+∑ k,K i k*rounded k : ℚ) : ℝ) = (x i : ℝ)+∑ k,(K i k : ℝ)*(rounded k : ℝ)
      push_cast
      rfl
    have hvalue : ‖WithLp.toLp 2 (fun i => ((x i+∑ k,K i k*rounded k : ℚ) : ℝ))‖ ≤
        (2 : ℝ)^((10*S+10)*B) := by
      rw [hcast,← hpower]
      calc
        ‖xR+y‖ ≤ 1+‖xR+y‖ := by linarith
        _ ≤ G^10*(1+‖xR‖) := hGrowth
        _ ≤ G^10*G^(10*S) := mul_le_mul_of_nonneg_left hNorm (by positivity)
        _ = _ := by rw [← pow_add]; congr 1; omega
    obtain ⟨Dk,kernel,hDk,hDkb,hK,hkb⟩ := LemmaCanonicalChartHeights.canonicalKernelHeight bits
      N d q S Q a v J K P hS hd hQ hQb ha hv chart
    exact LemmaTerminalWords.terminalWordFromRepresentationAndValue analytic S p d q Dstate Dk
      x stateNum K kernel rounded numerator hd hD hDk hstateEq hK hDb hDkb hgrid hvalue
  · cases hresult

#print axioms actualTerminalWordAtState

end LemmaActualTerminalWords


namespace LemmaActualTerminalWords

lemma actualReachedTerminalWordLength
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) (hTS : T ≤ S) :
    ∀ (i : Fin (T+1)) (words : List (List Bool)) (terminal : Fin d → ℚ),
      Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle (states i) words (Sum.inr terminal) →
      (Conway.Shared.convexBinaryCodec [d] [] (List.ofFn terminal)).length ≤ 10^15*(S+p+2)^12
 := by
  classical
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let G : ℝ := (2 : ℝ)^B
  have hnorm := LemmaActualStoredGrowth.actualReachedStateNorm accuracy bits analytic N d S Q p a v lambda
    objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero T states queries hstart hsteps
  have hdenom := LemmaActualStateDenominator.actualEveryStateDenominator bits assembly cumulative
    N d S Q p a v lambda objectiveOracle probabilityOracle hS hd hQ hQb ha hv
    T states queries hstart hsteps
  intro i words terminal step
  obtain ⟨D,hD,hDb,hRep⟩ := hdenom i
  have hDb' : D ≤ 2^(F+20*S^3) := by
    have hh : 20*T*S^2 ≤ 20*S*S^2 := by gcongr
    have hExp : F+20*T*S^2 ≤ F+20*S^3 := by nlinarith
    exact hDb.trans (Nat.pow_le_pow_right (by decide) hExp)
  have hNorm : 1+‖WithLp.toLp 2 (fun j => ((states i).2 j : ℝ))‖ ≤ G^(10*S) := by
    have hi : i.val ≤ S := (Nat.le_of_lt_succ i.isLt).trans hTS
    exact (hnorm i).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ G) (by omega))
  exact LemmaActualTerminalWords.actualTerminalWordAtState accuracy bits analytic N d S Q p D a v lambda
    objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero
    (states i) words terminal step hD hDb' hRep hNorm

#print axioms actualReachedTerminalWordLength


end LemmaActualTerminalWords


namespace LemmaActualStoredWords

lemma actualReachedStateWordLength
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (N d S Q p : ℕ) (a : Fin N → Fin d → ℤ) (v : Fin N → Fin d → ℚ)
    (lambda : Fin N → ℚ)
    (objectiveOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ))
    (probabilityOracle : (n q precision : ℕ) → (Fin n → Fin q → ℚ) →
      (Fin n → ℚ) → (Fin n → ℚ) → (Fin q → ℚ) → (Fin n → ℚ))
    (hS : 2 ≤ S) (hN : N ≤ S) (hd : d ≤ S) (hQ : 0 < Q) (hQb : Q ≤ 2 ^ S)
    (ha : ∀ i j, (a i j).natAbs ≤ 2 ^ (3 * S))
    (hv : ∀ i j, v i j = (a i j : ℚ) / (Q : ℚ))
    (hlambda : ∀ i, 0 < lambda i)
    (hlambdabits : ∀ i, (lambda i).num.natAbs ≤ 2 ^ S ∧ (lambda i).den ≤ 2 ^ S)
    (hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ
      (Set.range (fun i => WithLp.toLp 2 (fun l => (v i l : ℝ))))))
    (T : ℕ) (states : Fin (T+1) → Finset (Fin N) × (Fin d → ℚ))
    (queries : Fin T → List (List Bool)) (hstart : states 0 = (∅,0))
    (hsteps : ∀ i : Fin T, Conway.Shared.convexRecursiveStage N d S p v lambda objectiveOracle probabilityOracle
      (states i.castSucc) (queries i) (Sum.inl (states i.succ))) (hTS : T ≤ S) :
    ∀ i : Fin (T+1),
      (Conway.Shared.convexBinaryCodec ([N,d,p] ++ (states i).1.toList.map (fun j => j.val)) []
        ((List.finRange N).flatMap (fun j => (List.finRange d).map (v j)) ++
          List.ofFn lambda ++ List.ofFn (states i).2)).length ≤ 10^15*(S+p+2)^12
 := by
  classical
  let B : ℕ := 1000*(S+1)^4
  let F : ℕ := 2*(p+S+3)+16*B+16*S+64
  let H : ℕ := F+20*S^3+10*S*B
  have hheight := LemmaActualStoredGrowth.actualReachedStateHeights accuracy bits analytic assembly cumulative
    N d S Q p a v lambda objectiveOracle probabilityOracle hS hN hd hQ hQb ha hv hlambda hlambdabits hzero
    T states queries hstart hsteps
  have hSH : S ≤ H := by dsimp only [H,F]; omega
  have hpH : p ≤ H := by dsimp only [H,F]; omega
  have h3SH : 3*S ≤ H := by dsimp only [H,F]; omega
  have hvHeight (i : Fin N) (j : Fin d) :
      (v i j).num.natAbs ≤ 2^H ∧ (v i j).den ≤ 2^H := by
    have hh := LemmaRationalValueHeight.reducedHeightsFromRepresentation Q (a i j) (v i j) hQ (hv i j)
    exact ⟨(hh.1.trans (ha i j)).trans (Nat.pow_le_pow_right (by decide) h3SH),
      (hh.2.trans hQb).trans (Nat.pow_le_pow_right (by decide) hSH)⟩
  have hlHeight (i : Fin N) : (lambda i).num.natAbs ≤ 2^H ∧ (lambda i).den ≤ 2^H := by
    exact ⟨(hlambdabits i).1.trans (Nat.pow_le_pow_right (by decide) hSH),
      (hlambdabits i).2.trans (Nat.pow_le_pow_right (by decide) hSH)⟩
  have hcap : F+20*T*S^2+10*T*B ≤ H := by
    dsimp only [H]
    have hh : 20*T*S^2+10*T*B ≤ 20*S*S^2+10*S*B := by gcongr
    nlinarith
  intro i
  have hxHeight (j : Fin d) : ((states i).2 j).num.natAbs ≤ 2^H ∧ ((states i).2 j).den ≤ 2^H := by
    have hh := hheight i j
    exact ⟨hh.1.trans (Nat.pow_le_pow_right (by decide) hcap),
      hh.2.trans (Nat.pow_le_pow_right (by decide) (by omega : F+20*T*S^2 ≤ H))⟩
  have hcodec := LemmaStateCodec.stateWordLengthFromHeights analytic N d p S H v (states i).2 lambda (states i).1
    hN hd hSH hpH hvHeight hlHeight hxHeight
  exact hcodec.trans (LemmaStateCodec.stateLengthPolynomialEnvelope bits S p hS)

#print axioms actualReachedStateWordLength

end LemmaActualStoredWords


theorem Conway.Proofs.convexRecursiveTraceAccuracyAndSize
    (accuracy : Conway.Targets.convexRecursiveAccuracyEstimates)
    (bits : Conway.Targets.convexOriginalInputBitBounds)
    (analytic : Conway.Targets.convexObjectiveAnalyticEncoding)
    (assembly : Conway.Targets.convexStageAssemblyEstimates)
    (cumulative : Conway.Targets.convexCumulativeDenominator)
    (heavy : Conway.Targets.convexComputedHeavyStage)
    (prefixContract : Conway.Targets.convexRecursivePrefixInvariants) :
    Conway.Targets.convexRecursiveTraceAccuracyAndSize := by
  classical
  refine ⟨10^15,12,by norm_num,?_⟩
  intro N d S Q p a v lambda objectiveOracle probabilityOracle
    hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
  dsimp only
  constructor
  · exact LemmaComputedFiniteTrace.computedFiniteTraceExists prefixContract
      N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
  · intro T states queries terminalQueries terminal hstart hsteps hterminal
    have hpref := prefixContract N d S Q p a v lambda objectiveOracle probabilityOracle
      hS hNpos hN hd hQpos hQ ha hv hlambda hlambdabits hzero hObj hEval
      T states queries hstart hsteps
    have hT : T ≤ d := hpref.1
    have hTS : T ≤ S := hT.trans hd
    have hstatewords := LemmaActualStoredWords.actualReachedStateWordLength
      accuracy bits analytic assembly cumulative N d S Q p a v lambda
      objectiveOracle probabilityOracle hS hN hd hQpos hQ ha hv hlambda hlambdabits hzero
      T states queries hstart hsteps hTS
    have hquerywords := LemmaActualQueryWords.actualReachedQueryWordLength
      accuracy bits analytic assembly cumulative N d S Q p a v lambda
      objectiveOracle probabilityOracle hS hN hd hQpos hQ ha hv hlambda hlambdabits hzero
      T states queries hstart hsteps hTS
    have hlastwords := hquerywords (Fin.last T) terminalQueries (Sum.inr terminal) hterminal
    have hterminalword := LemmaActualTerminalWords.actualReachedTerminalWordLength
      accuracy bits analytic assembly cumulative N d S Q p a v lambda
      objectiveOracle probabilityOracle hS hN hd hQpos hQ ha hv hlambda hlambdabits hzero
      T states queries hstart hsteps hTS (Fin.last T) terminalQueries terminal hterminal
    refine ⟨hT,hstatewords,?_,hlastwords.1,hlastwords.2,hterminalword,?_⟩
    · intro i
      exact ⟨LemmaActualQueryWords.continuedStageQueryLength N d S p v lambda
        objectiveOracle probabilityOracle (states i.castSucc) (states i.succ) (queries i) (hsteps i),
        (hquerywords i.castSucc (queries i) (Sum.inl (states i.succ)) (hsteps i)).2⟩
    · intro root hroot
      apply LemmaActualStageAccuracy.actualFiniteTraceParameterAccuracy accuracy bits heavy assembly
        N d S Q p a v lambda objectiveOracle probabilityOracle hS hN hd hQpos hQ ha hv hlambda hzero
        T states queries terminalQueries terminal hstart hsteps hterminal hT root
      change (∑ i, ((lambda i : ℝ) * Real.exp
        (inner ℝ (WithLp.toLp 2 (fun j => (v i j : ℝ))) root)) •
          WithLp.toLp 2 (fun j => (v i j : ℝ))) = 0
      have hscore (i : Fin N) : inner ℝ (WithLp.toLp 2 (fun j => (v i j : ℝ))) root =
          ∑ j, (v i j : ℝ) * root j := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp_rw [hscore]
      exact hroot

#print axioms Conway.Proofs.convexRecursiveTraceAccuracyAndSize
