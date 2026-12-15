import ConwayLane.DoubleCopy.Lemmas
import Mathlib

open Polynomial TensorProduct
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

namespace BzSix
variable {R Q : Type} [CommRing R] [CommRing Q] [Algebra R Q]

def cut (w : Q →ₗ[R] R) : (Q ⊗[R] Q) →ₗ[R] Q :=
  (TensorProduct.lid R Q).toLinearMap.comp (TensorProduct.map w LinearMap.id)

lemma pureCut (w : Q →ₗ[R] R) (v z : Q) :
    cut w (v ⊗ₜ[R] z) = w v • z := by
  simp [cut]

lemma balanced (L : Q →ₗ[R] R) (D : Q ⊗[R] Q)
    (bal : ∀ z : Q, (z ⊗ₜ[R] (1:Q)) * D = ((1:Q) ⊗ₜ[R] z) * D)
    (flip : Algebra.TensorProduct.comm R Q Q D = D)
    (unit : cut L D = 1) :
    (∀ z : Q, cut (L.comp (LinearMap.mul R Q z)) D = z) ∧
    (∀ w : Q →ₗ[R] R, ∀ z : Q, L (cut w D * z) = w z) ∧
    (∀ w v : Q →ₗ[R] R, L (cut w D * cut v D) = w (cut v D) ∧ w (cut v D) = v (cut w D)) := by
  have left (z : Q) (H : Q ⊗[R] Q) :
      cut (L.comp (LinearMap.mul R Q z)) H = cut L ((z ⊗ₜ[R] (1:Q)) * H) := by
    induction H using TensorProduct.inductionOn with
    | tmul a b => simp [pureCut, Algebra.TensorProduct.tmul_mul_tmul]
    | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb]
  have right (z : Q) (H : Q ⊗[R] Q) :
      cut L (((1:Q) ⊗ₜ[R] z) * H) = z * cut L H := by
    induction H using TensorProduct.inductionOn with
    | tmul a b => simp [pureCut, Algebra.TensorProduct.tmul_mul_tmul ]
    | add a b ha hb => rw [mul_add,map_add,map_add,mul_add,ha,hb]
  have swap (w v : Q →ₗ[R] R) (H : Q ⊗[R] Q) :
      v (cut w H) = w (cut v (Algebra.TensorProduct.comm R Q Q H)) := by
    induction H using TensorProduct.inductionOn with
    | tmul a b => simp [pureCut, Algebra.TensorProduct.comm_tmul, mul_comm]
    | add a b ha hb => simp only [map_add, ha,hb]
  have fst (z : Q) : cut (L.comp (LinearMap.mul R Q z)) D = z := by
    rw [left, bal, right, unit, mul_one]
  have snd (w : Q →ₗ[R] R) (z : Q) : L (cut w D * z) = w z := by
    rw [mul_comm]
    exact (swap w (L.comp (LinearMap.mul R Q z)) D).trans (by rw [flip, fst])
  exact ⟨fst,snd,fun w v => ⟨snd w _, by rw [←snd w, mul_comm, snd]⟩⟩

lemma qtrace (F J : R[X][X]) (u : R)
    (nf : ∀ h : R[X][X], ∃! z : R[X] × R[X],
      z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧
        ∃ m n : R[X][X], h = C z.1 + C z.2 * X + F*m + J*n)
    (j : (R[X][X] ⧸ Ideal.span ({F,J} : Set R[X][X])) ≃ₐ[R] Q) :
    let π := j.toAlgHom.comp (Ideal.Quotient.mkₐ R (Ideal.span ({F,J} : Set R[X][X])))
    ∃ tr : Q →ₗ[R] R, ∀ v w : R[X], v.natDegree ≤ 2 → w.natDegree ≤ 2 →
      tr (π (C v + C w * X)) = u * w.coeff 2 := by
  classical
  let I := Ideal.span ({F,J} : Set R[X][X])
  intro π
  have sur : Function.Surjective π := j.surjective.comp (Ideal.Quotient.mk_surjective (I:=I))
  have eq (h l : R[X][X]) : π h = π l ↔ ∃ m n, h = l + F*m + J*n := by
    change j (Ideal.Quotient.mk I h) = j (Ideal.Quotient.mk I l) ↔ _
    rw [j.injective.eq_iff, Ideal.Quotient.eq, Ideal.mem_span_pair]
    constructor
    · rintro ⟨m,n,hh⟩
      exact ⟨m,n,by linear_combination -hh⟩
    · rintro ⟨m,n,hh⟩
      exact ⟨m,n,by linear_combination -hh⟩
  have ex (x : Q) : ∃! z : R[X] × R[X], z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧ x = π (C z.1 + C z.2 * X) := by
    obtain ⟨h,rfl⟩ := sur x
    simp_rw [eq]
    exact nf h
  choose f hf using fun x => (ex x).exists
  have val (v w : R[X]) (hv : v.natDegree ≤ 2) (hw : w.natDegree ≤ 2) :
      f (π (C v + C w * X)) = (v,w) := (ex _).unique (hf _) ⟨hv,hw,rfl⟩
  have rule (x : Q) (v w : R[X]) (hv : v.natDegree ≤ 2) (hw : w.natDegree ≤ 2)
      (hx : x = π (C v + C w * X)) : f x = (v,w) := by rw [hx, val v w hv hw]
  let tr : Q →ₗ[R] R :=
    { toFun := fun x => u * (f x).2.coeff 2
      map_add' := by
        intro x y
        rw [rule (x+y) ((f x).1 + (f y).1) ((f x).2 + (f y).2)
          (natDegree_add_le_of_degree_le (hf x).1 (hf y).1)
          (natDegree_add_le_of_degree_le (hf x).2.1 (hf y).2.1) (by
            have hx := (hf x).2.2
            have hy := (hf y).2.2
            simp only [map_add, add_mul] at hx hy ⊢
            linear_combination hx + hy)]
        simp [mul_add]
      map_smul' := by
        intro l x
        rw [rule (l • x) (C l * (f x).1) (C l * (f x).2)
          ((natDegree_C_mul_le ..).trans (hf x).1)
          ((natDegree_C_mul_le ..).trans (hf x).2.1) (by
            rw [map_mul,map_mul,mul_assoc,← mul_add,map_mul,←(hf x).2.2,Algebra.smul_def]
            change _ = π (algebraMap R (R[X][X]) l) * x
            rw [AlgHom.commutes])]
        simp [coeff_C_mul, mul_left_comm] }
  exact ⟨tr,fun v w hv hw => by change u * _ = _; simp only [val v w hv hw]⟩

section Det
variable {S : Type} [CommRing S]

def f (p q r s d x y : S) := y^2 - (p*x^2+r*x+d+(q*x+s)*y)
def g (t a b c e k x y : S) := x^3-(a*x^2+c*x+k)-(t*x^2+b*x+e)*y
def bez (p q r s t a b c e x y X Y : S) :=
  (x^2+x*X+X^2-a*(x+X)-c-(t*(x+X)+b)*y)*(y+Y-q*X-s) -
  (t*X^2+b*X+e)*(p*(x+X)+q*y+r)

lemma detProps (p q r s d t a b c e k x y X Y : S)
    (fx : f p q r s d x y = 0) (fy : f p q r s d X Y = 0)
    (gx : g t a b c e k x y = 0) (gy : g t a b c e k X Y = 0) :
    let D := bez p q r s t a b c e x y X Y
    x * D = X * D ∧ y * D = Y * D ∧ bez p q r s t a b c e X Y x y = D ∧
    D =
      ((X^2-a*X-c)*(Y-q*X-s)-(t*X^2+b*X+e)*(p*X+r)-(t*X+b)*d-t*p*k) +
      x * (-(p*t+q)*X^2 + X*Y + X*(a*q-b*p-r*t-s)-Y*a+a*s-b*r-c*p*t-d*t-e*p) +
      x^2 * (-(p*t+q)*X+Y-a*p*t-b*p-r*t-s) +
      y * (X^2-X*Y*t-X*a-Y*b-c-e*p*t-e*q) +
      (x*y) * (X-Y*t-a-b*p*t-b*q) + (x^2*y) * (1-t*(p*t+q)) := by
  dsimp only [bez]
  unfold f at fx fy
  unfold g at gx gy
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination (y+Y-q*X-s)*(gx-gy) + (t*X^2+b*X+e)*(fx-fy)
  · linear_combination (x^2+x*X+X^2-a*(x+X)-c-(t*(x+X)+b)*y)*(fx-fy) + (p*(x+X)+q*y+r)*(gx-gy)
  · linear_combination (t*(x+X)+b)*(fx-fy) - q*(gx-gy)
  · linear_combination -(t*(x+X)+b)*fx - t*p*gx
end Det

lemma detQ (p q r s d t a b c e k u : R) (hu : u*(1-t*(p*t+q)) = 1)
    (x y : Q) (tr : Q →ₗ[R] R)
    (ht : tr 1 = 0 ∧ tr x = 0 ∧ tr (x^2) = 0 ∧ tr y = 0 ∧ tr (x*y) = 0 ∧ tr (x^2*y) = u)
    (hf : f (algebraMap R Q p) (algebraMap R Q q) (algebraMap R Q r) (algebraMap R Q s) (algebraMap R Q d) x y = 0)
    (hg : g (algebraMap R Q t) (algebraMap R Q a) (algebraMap R Q b) (algebraMap R Q c) (algebraMap R Q e) (algebraMap R Q k) x y = 0) :
    let i := algebraMap R (TensorProduct R Q Q)
    let l := (Algebra.TensorProduct.includeLeft : Q →ₐ[R] TensorProduct R Q Q)
    let h := (Algebra.TensorProduct.includeRight : Q →ₐ[R] TensorProduct R Q Q)
    let D := bez (i p) (i q) (i r) (i s) (i t) (i a) (i b) (i c) (i e) (l x) (l y) (h x) (h y)
    (l x * D = h x * D ∧ l y * D = h y * D) ∧
    Algebra.TensorProduct.comm R Q Q D = D ∧ cut tr D = 1 := by
  intro i l h D
  obtain ⟨ex,ey,es,ed⟩ := detProps (i p) (i q) (i r) (i s) (i d) (i t) (i a) (i b)
    (i c) (i e) (i k) (l x) (l y) (h x) (h y)
    (by simpa only [f,map_sub,map_add,map_mul,map_pow,AlgHom.commutes,map_zero] using congrArg l hf)
    (by simpa only [f,map_sub,map_add,map_mul,map_pow,AlgHom.commutes,map_zero] using congrArg h hf)
    (by simpa only [g,map_sub,map_add,map_mul,map_pow,AlgHom.commutes,map_zero] using congrArg l hg)
    (by simpa only [g,map_sub,map_add,map_mul,map_pow,AlgHom.commutes,map_zero] using congrArg h hg)
  refine ⟨⟨ex,ey⟩,?_,?_⟩
  · dsimp only [D,bez,i]
    have flipL (z : Q) : Algebra.TensorProduct.comm R Q Q (l z) = h z := rfl
    have flipH (z : Q) : Algebra.TensorProduct.comm R Q Q (h z) = l z := rfl
    simp only [map_mul,map_sub,map_pow,map_add, AlgEquiv.commutes,flipL,flipH]
    exact es
  · obtain ⟨h0,h1,h2,h3,h4,h5⟩ := ht
    have ev (z v : Q) : cut tr (l z * h v) = tr z • v := by
      simp only [l,h,Algebra.TensorProduct.includeLeft_apply,Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one,one_mul,pureCut]
    let m := algebraMap R Q
    let v0 := ((x^2-m a*x-m c)*(y-m q*x-m s)-(m t*x^2+m b*x+m e)*(m p*x+m r)-(m t*x+m b)*m d-m t*m p*m k)
    let v1 := -(m p*m t+m q)*x^2 + x*y + x*(m a*m q-m b*m p-m r*m t-m s)-y*m a+m a*m s-m b*m r-m c*m p*m t-m d*m t-m e*m p
    let v2 := -(m p*m t+m q)*x+y-m a*m p*m t-m b*m p-m r*m t-m s
    let v3 := x^2-x*y*m t-x*m a-y*m b-m c-m e*m p*m t-m e*m q
    let v4 := x-y*m t-m a-m b*m p*m t-m b*m q
    have expand : D = l 1*h v0 + l x*h v1 + l (x^2)*h v2 + l y*h v3 + l (x*y)*h v4 +
        l (x^2*y)*h (m (1-t*(p*t+q))) := by
      simp only [v0,v1,v2,v3,v4,m,map_one,one_mul,map_mul,map_sub,map_pow,map_add,map_neg,AlgHom.commutes]
      exact ed
    rw [expand]
    simp only [map_add,ev,h0,h1,h2,h3,h4,h5,zero_smul,zero_add]
    rw [Algebra.smul_def]
    dsimp only [m]
    rw [←map_mul,hu,map_one]

lemma move_all (π : R[X][X] →ₐ[R] Q) (sur : Function.Surjective π)
    (l h : Q →ₐ[R] (Q ⊗[R] Q)) (D : Q ⊗[R] Q)
    (ex : l (π (C X))*D = h (π (C X))*D)
    (ey : l (π X)*D = h (π X)*D) : ∀ z, l z*D = h z*D := by
  have add (v w : Q) (hv : l v*D = h v*D) (hw : l w*D = h w*D) :
      l (v+w)*D = h (v+w)*D := by rw [map_add,map_add,add_mul,add_mul,hv,hw]
  have mul (v w : Q) (hv : l v*D = h v*D) (hw : l w*D = h w*D) :
      l (v*w)*D = h (v*w)*D := by rw [map_mul,map_mul]; linear_combination l w*hv + h v*hw
  intro z
  obtain ⟨H,rfl⟩ := sur z
  induction H using Polynomial.induction_on with
  | C v =>
    induction v using Polynomial.induction_on with
    | C r =>
      change l (π (algebraMap R (R[X][X]) r))*D = h (π (algebraMap R (R[X][X]) r))*D
      rw [π.commutes, l.commutes, h.commutes]
    | add v w hv hw => rw [map_add,map_add]; exact add _ _ hv hw
    | monomial n r ih =>
      rw [pow_succ,←mul_assoc,map_mul C,map_mul π]
      exact mul _ _ ih ex
  | add v w hv hw => rw [map_add]; exact add _ _ hv hw
  | monomial n r ih =>
    rw [pow_succ,←mul_assoc,map_mul π]
    exact mul _ _ ih ey

end BzSix
open BzSix

theorem Conway.Proofs.sixPointResidueDuality :
    Conway.Targets.sixPointCriticalFrame → Conway.Targets.sixPointResidueDuality := by
  intro frame
  unfold Conway.Targets.sixPointResidueDuality
  intro R _ p q r s d t a b c e k u hu A B G L F J I Q _ _ j x y i l h D read
  let π := j.toAlgHom.comp (Ideal.Quotient.mkₐ R I)
  have sur : Function.Surjective π := j.surjective.comp (Ideal.Quotient.mk_surjective (I:=I))
  have hf0 : π F = 0 := by
    change j (Ideal.Quotient.mk I F) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show F ∈ I from Ideal.subset_span (by simp)), map_zero]
  have hg0 : π J = 0 := by
    change j (Ideal.Quotient.mk I J) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show J ∈ I from Ideal.subset_span (by simp)), map_zero]
  have cst (v : R) : π (C (C v)) = algebraMap R Q v := π.commutes v
  have ex : π (C X) = x := rfl
  have ey : π X = y := rfl
  have hf : f (algebraMap R Q p) (algebraMap R Q q) (algebraMap R Q r) (algebraMap R Q s) (algebraMap R Q d) x y = 0 := by
    simpa only [f,F,A,B,map_pow,map_sub,map_add,map_mul,cst,ex,ey] using hf0
  have hg : g (algebraMap R Q t) (algebraMap R Q a) (algebraMap R Q b) (algebraMap R Q c) (algebraMap R Q e) (algebraMap R Q k) x y = 0 := by
    simpa only [g,J,G,L,map_pow,map_sub,map_add,map_mul,map_neg,neg_mul,←sub_eq_add_neg,cst,ex,ey] using hg0
  unfold Conway.Targets.sixPointCriticalFrame at frame
  obtain ⟨tr,ht⟩ := qtrace F J u (frame R p q r s d t a b c e k u hu) j
  change ∀ v w : R[X], v.natDegree ≤ 2 → w.natDegree ≤ 2 →
      tr (π (C v + C w * X)) = u * w.coeff 2 at ht
  have h0 : tr 1 = 0 := by simpa using ht 1 0 (by simp) (by simp)
  have h1 : tr x = 0 := by simpa [ex] using ht X 0 (natDegree_X_le.trans (by decide)) (by simp)
  have h2 : tr (x^2) = 0 := by simpa [ex] using ht (X^2) 0 (natDegree_X_pow_le _) (by simp)
  have h3 : tr y = 0 := by simpa [ey, coeff_one] using ht 0 1 (by simp) (by simp)
  have h4 : tr (x*y) = 0 := by simpa [ex,ey, coeff_X] using ht 0 X (by simp) (natDegree_X_le.trans (by decide))
  have h5 : tr (x^2*y) = u := by simpa [ex,ey, coeff_X_pow] using ht 0 (X^2) (by simp) (natDegree_X_pow_le _)
  obtain ⟨⟨cx,cy⟩,cs,cu⟩ := detQ p q r s d t a b c e k u hu x y tr ⟨h0,h1,h2,h3,h4,h5⟩ hf hg
  have bal := move_all π sur l h D cx cy
  exact ⟨tr,h0,h1,h2,h3,h4,h5,bal,balanced tr D bal cs cu⟩
