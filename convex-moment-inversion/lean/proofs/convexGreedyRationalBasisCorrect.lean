import ConwayLane.Nla.Lemmas

open scoped BigOperators

set_option maxHeartbeats 2000000

namespace LemmaGreedyBasis

lemma gramCriterion (N d : ℕ) (v : Fin N → Fin d → ℚ) (rows : List (Fin N)) :
    (Matrix.det (fun i j : Fin rows.length =>
      ∑ k, v (rows.get i) k*v (rows.get j) k)) ≠ 0 ↔
    LinearIndependent ℝ (fun i : Fin rows.length =>
      WithLp.toLp 2 (fun k => (v (rows.get i) k : ℝ))) := by
  let G : Matrix (Fin rows.length) (Fin rows.length) ℚ :=
    fun i j => ∑ k, v (rows.get i) k*v (rows.get j) k
  let w : Fin rows.length → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (v (rows.get i) k : ℝ))
  have hmap : G.map (Rat.castHom ℝ) = Matrix.gram ℝ w := by
    ext i j
    change ((∑ k, v (rows.get i) k*v (rows.get j) k : ℚ) : ℝ) = inner ℝ (w i) (w j)
    push_cast
    simp only [w,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hdet : ((G.det : ℚ) : ℝ) = (Matrix.gram ℝ w).det := by
    calc
      _ = (G.map (Rat.castHom ℝ)).det := (Rat.castHom ℝ).map_det _
      _ = _ := congrArg Matrix.det hmap
  change G.det ≠ 0 ↔ LinearIndependent ℝ w
  rw [← Matrix.det_gram_ne_zero_iff_linearIndependent,← hdet]
  exact_mod_cast (Iff.rfl : G.det ≠ 0 ↔ G.det ≠ 0)

lemma rangeGet (N d : ℕ) (w : Fin N → EuclideanSpace ℝ (Fin d)) (rows : List (Fin N)) :
    Set.range (fun i : Fin rows.length => w (rows.get i)) = w '' {i : Fin N | i ∈ rows} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rows.get i,List.get_mem rows i,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
    exact ⟨j,congrArg w hj⟩

lemma imageAppend (N d : ℕ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (rows : List (Fin N)) (b : Fin N) :
    w '' {i : Fin N | i ∈ rows++[b]} = insert (w b) (w '' {i : Fin N | i ∈ rows}) := by
  ext x
  simp only [Set.mem_image,Set.mem_setOf_eq,List.mem_append,List.mem_singleton,Set.mem_insert_iff]
  aesop

lemma independentAppend (N d : ℕ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (rows : List (Fin N)) (b : Fin N) :
    LinearIndependent ℝ (fun i : Fin (rows++[b]).length => w ((rows++[b]).get i)) ↔
      LinearIndependent ℝ (fun i : Fin rows.length => w (rows.get i)) ∧
        w b ∉ Submodule.span ℝ (w '' {i : Fin N | i ∈ rows}) := by
  have hf : (fun i : Fin (rows.length+1) =>
      w ((rows++[b])[i.val]'(by simpa using i.isLt))) =
      Fin.snoc (fun i : Fin rows.length => w (rows.get i)) (w b) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.coe_castSucc,Fin.snoc_castSucc]
      rw [List.getElem_append_left j.isLt]
      rfl
  have hlen : (rows++[b]).length = rows.length+1 := by simp
  have hcomp : (fun i : Fin (rows++[b]).length => w ((rows++[b]).get i)) ∘
      finCongr hlen.symm = Fin.snoc (fun i : Fin rows.length => w (rows.get i)) (w b) := by
    funext i
    simpa only [Function.comp_apply,List.get_eq_getElem,finCongr_apply_coe] using congrFun hf i
  rw [← linearIndependent_equiv' (finCongr hlen.symm) hcomp,linearIndependent_finSnoc]
  rw [rangeGet N d w rows]

lemma spanAppendCongr (N d : ℕ) (w : Fin N → EuclideanSpace ℝ (Fin d))
    (rows source : List (Fin N)) (b : Fin N)
    (h : Submodule.span ℝ (w '' {i : Fin N | i ∈ rows}) =
      Submodule.span ℝ (w '' {i : Fin N | i ∈ source})) :
    Submodule.span ℝ (w '' {i : Fin N | i ∈ rows++[b]}) =
      Submodule.span ℝ (w '' {i : Fin N | i ∈ source++[b]}) := by
  rw [imageAppend,imageAppend,Submodule.span_insert,Submodule.span_insert,h]

end LemmaGreedyBasis

theorem Conway.Proofs.convexGreedyRationalBasisCorrect :
    Conway.Targets.convexGreedyRationalBasisCorrect := by
  classical
  intro N d v source nonsingular hflag
  let w : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i => WithLp.toLp 2 (fun k => (v i k : ℝ))
  let scan := fun l => Conway.Shared.convexGreedyRationalBasisData N d v l nonsingular
  let Inv := fun (l : List (Fin N)) (result : List (Fin N) × List (List (Fin N))) =>
    result.1.Sublist l ∧
    LinearIndependent ℝ (fun i : Fin result.1.length => w (result.1.get i)) ∧
    Submodule.span ℝ (w '' {i : Fin N | i ∈ result.1}) =
      Submodule.span ℝ (w '' {i : Fin N | i ∈ l}) ∧
    result.1.length ≤ d ∧ result.2.length = l.length ∧
    ∀ candidate ∈ result.2, candidate.Sublist l ∧ candidate.length ≤ d+1
  have all (l : List (Fin N)) : Inv l (scan l) := by
    induction l using List.reverseRecOn with
    | nil => simp [Inv,scan,Conway.Shared.convexGreedyRationalBasisData]
    | append_singleton l b ih =>
      let rows := (scan l).1
      let tests := (scan l).2
      let candidate := rows++[b]
      let gram : Matrix (Fin candidate.length) (Fin candidate.length) ℚ :=
        fun i j => ∑ k, v (candidate.get i) k*v (candidate.get j) k
      dsimp only [Inv] at ih
      obtain ⟨hsub,hli,hspan,hlen,hcount,hrecords⟩ := ih
      have hsourceSub : l.Sublist (l++[b]) := by
        simpa using (List.Sublist.refl l).append (List.nil_sublist [b])
      have hcandsub : candidate.Sublist (l++[b]) := hsub.append (List.Sublist.refl [b])
      have hcandlen : candidate.length ≤ d+1 := by
        dsimp only [candidate]
        simp only [List.length_append,List.length_singleton]
        exact Nat.add_le_add_right hlen 1
      have hrecordsNew : ∀ rec ∈ tests++[candidate],
          rec.Sublist (l++[b]) ∧ rec.length ≤ d+1 := by
        intro rec hrec
        rcases List.mem_append.mp hrec with hold | hnew
        · exact ⟨(hrecords rec hold).1.trans hsourceSub,(hrecords rec hold).2⟩
        · have heq : rec = candidate := List.mem_singleton.mp hnew
          subst rec
          exact ⟨hcandsub,hcandlen⟩
      have hcountNew : (tests++[candidate]).length = (l++[b]).length := by
        simp only [List.length_append,List.length_singleton]
        exact congrArg (fun t => t+1) hcount
      have hupdate : scan (l++[b]) =
          (if nonsingular candidate.length gram then candidate else rows,tests++[candidate]) := by
        dsimp only [scan,Conway.Shared.convexGreedyRationalBasisData,rows,tests,candidate,gram]
        rw [List.foldl_append]
        rfl
      have hsp := LemmaGreedyBasis.spanAppendCongr N d w rows l b hspan
      rw [hupdate]
      by_cases htest : nonsingular candidate.length gram = true
      · simp only [if_pos htest]
        dsimp only [Inv]
        have hnewLI : LinearIndependent ℝ (fun i : Fin candidate.length => w (candidate.get i)) :=
          (LemmaGreedyBasis.gramCriterion N d v candidate).mp ((hflag candidate.length gram).mp htest)
        have hnewLen : candidate.length ≤ d := by
          simpa using hnewLI.fintype_card_le_finrank
        exact ⟨hcandsub,hnewLI,hsp,hnewLen,hcountNew,hrecordsNew⟩
      · simp only [if_neg htest]
        dsimp only [Inv]
        have hdep : ¬ LinearIndependent ℝ (fun i : Fin candidate.length => w (candidate.get i)) := by
          intro hh
          exact htest ((hflag candidate.length gram).mpr ((LemmaGreedyBasis.gramCriterion N d v candidate).mpr hh))
        have hb : w b ∈ Submodule.span ℝ (w '' {i : Fin N | i ∈ rows}) := by
          by_contra hn
          exact hdep ((LemmaGreedyBasis.independentAppend N d w rows b).mpr ⟨hli,hn⟩)
        have hspanNew : Submodule.span ℝ (w '' {i : Fin N | i ∈ rows}) =
            Submodule.span ℝ (w '' {i : Fin N | i ∈ l++[b]}) := by
          rw [← hsp,LemmaGreedyBasis.imageAppend,Submodule.span_insert_eq_span hb]
        exact ⟨hsub.trans hsourceSub,hli,hspanNew,hlen,hcountNew,hrecordsNew⟩
  exact all source

#print axioms Conway.Proofs.convexGreedyRationalBasisCorrect

