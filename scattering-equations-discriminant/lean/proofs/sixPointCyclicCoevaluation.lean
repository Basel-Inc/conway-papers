import ConwayLane.DoubleCopy.Lemmas
import Mathlib
def LatticeAct.pointIdentity : Prop :=
∀ (R : Type) [CommRing R] (x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k : R),
  E+F+G+P+Q+S=2*(A+B+C0+D) → U=E+F+G-(A+B+C0) → V=E+P+Q-(A+B+D) →
  W=F+P+S-(A+C0+D) → H=G+Q+S-(B+C0+D) →
  A*u+B*v+C0*w+D=0 → E*(u*v)+F*(u*w)+G*(v*w)+P*u+Q*v+S*w=0 →
  U*(u*v*w)+V*(u*v)+W*(u*w)+H*(v*w)=0 →
  A*x+B*y+C0*z+D=0 → E*(x*y)+F*(x*z)+G*(y*z)+P*x+Q*y+S*z=0 →
  U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0 →
  IsUnit (B*G*C0) → IsUnit (A*B*U*F) →
  IsUnit (x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))) → IsUnit (u*v*w*(u-v)*(u-w)*(v-w)) →
  B*G*p= -A*F → B*G*q=C0*E-B*F-A*G → B*G*r=C0*P-D*F-A*S →
  B*G*s=C0*Q-D*G-B*S → B*G*d= -D*S → A*F*t=C0*E-B*F →
  A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F →
  A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*Q-D*G-B*S)+H*(C0*E-B*F-A*G)) →
  A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S) →
  A*B*U*F*e=B*G*H*D+B*H*(C0*Q-D*G-B*S) → A*B*U*F*k= -B*H*D*S →
  let L := E-A-B
  let M := F-A-C0
  let N := G-B-C0
  let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
  let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
  let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
  let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : R) =>
    if p j < q j ∧ p i < q i then a else 0
  let K := fun j i : Fin 6 =>
    -((H+before j i i2 i1 L+before j i i3 i1 M) *
      (W+before j i i1 i2 L+before j i i3 i2 N) *
      (V+before j i i1 i3 M+before j i i2 i3 N))
  let Bp : Fin 6 → R := ![x*(x-y)*(y-z)*(z-1),x*(x-z)*(z-y)*(y-1),y*(y-x)*(x-z)*(z-1),y*(y-z)*(z-x)*(x-1),z*(z-x)*(x-y)*(y-1),z*(z-y)*(y-x)*(x-1)]
  let Cp : Fin 6 → R := ![u*(u-v)*(v-w),u*(u-w)*(w-v),v*(v-u)*(u-w),v*(v-w)*(w-u),w*(w-u)*(u-v),w*(w-v)*(v-u)]
  let V0 := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
  let bez := (x^2+x*u+u^2-a*(x+u)-c-(t*(x+u)+b)*y)*(y+v-q*u-s) -
    (t*u^2+b*u+e)*(p*(x+u)+q*y+r)
  C0 * (V0 * (∑ i : Fin 6, ∑ j : Fin 6, Ring.inverse (Bp i) * K j i *
      Ring.inverse (Cp j))) = A*B*U*F * bez


set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Polynomial TensorProduct
open scoped TensorProduct
namespace LatticeAct
variable {R Q : Type} [CommRing R] [CommRing Q] [Algebra R Q]

def cut (w : Q →ₗ[R] R) : (Q ⊗[R] Q) →ₗ[R] Q :=
  (TensorProduct.lid R Q).toLinearMap.comp (TensorProduct.map w LinearMap.id)

lemma pureCut (w : Q →ₗ[R] R) (v z : Q) :
    cut w (v ⊗ₜ[R] z) = w v • z := by
  simp [cut]


abbrev L : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeLeft
abbrev H : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeRight
def ten (B C : Fin 6 → Q) (K : Fin 6 → Fin 6 → R) : Q ⊗[R] Q :=
  ∑ i, ∑ j, K j i • (B i ⊗ₜ[R] C j)
def obs (ρ : Q →ₗ[R] R) (A : Fin 6 → Q) (g : Q) := fun i => ρ (A i*g)
def rb (C : Fin 6 → Q) (K : Fin 6 → Fin 6 → R) : (Fin 6 → R) →ₗ[R] Q where
  toFun := fun b => ∑ i, ∑ j, (b i * K j i) • C j
  map_add' := by intros; simp only [Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply,Finset.smul_sum,smul_smul]
def rc (B : Fin 6 → Q) (K : Fin 6 → Fin 6 → R) : (Fin 6 → R) →ₗ[R] Q where
  toFun := fun c => ∑ i, ∑ j, (K j i * c j) • B i
  map_add' := by intros; simp only [Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.smul_sum,smul_smul]
                   ; apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; rw [mul_left_comm]

lemma rev (f : Q →ₗ[R] (Fin 6 → R)) (hf : Function.Surjective f)
    (O : Q → Fin 6 → R) (G : (Fin 6 → R) →ₗ[R] Q)
    (hgo : ∀ q, G (O q)=q) : ∀ v, O (G v)=v := by
  have hg : Function.Surjective G := fun q => ⟨O q,hgo q⟩
  have hg' : Function.Injective G :=
    Function.Injective.of_comp (Module.End.injective_of_surjective_fin
      (f:=f.comp G) (hf.comp hg))
  exact fun v => hg' (hgo _)

lemma cut_left (tr : Q →ₗ[R] R) (z : Q) (D : Q ⊗[R] Q) :
    cut (tr.comp (LinearMap.mul R Q z)) D = cut tr (((L (R:=R)) z)*D) := by
  change _ = cut tr ((z ⊗ₜ[R] (1:Q))*D)
  induction D using TensorProduct.inductionOn with
  | tmul a b => simp [pureCut, Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb => rw [mul_add,map_add,map_add,ha,hb]

lemma use (f : Q →ₗ[R] (Fin 6 → R)) (hf : Function.Surjective f)
    (B C : Fin 6 → Q) (K : Fin 6 → Fin 6 → R)
    (tr : Q →ₗ[R] R) (D : Q ⊗[R] Q) (Z : Q)
    (coe : (L (R:=R)) Z * ten B C K = D)
    (hz : ∀ z, cut (tr.comp (LinearMap.mul R Q z)) D = z) :
    let ρ := tr.comp (LinearMap.mul R Q Z)
    (∀ g, rb C K (obs ρ B g) = g) ∧ (∀ g, rc B K (obs ρ C g) = g) ∧
    (∀ b, obs ρ B (rb C K b) = b) ∧ (∀ c, obs ρ C (rc B K c) = c) ∧
    (∀ b c, ρ (rb C K b * rc B K c) = ∑ i, ∑ j, b i * K j i * c j) ∧
    (∀ g h b c, obs ρ B g=b → obs ρ C h=c →
      rb C K b * rc B K c=g*h ∧ ρ (g*h)=∑ i, ∑ j, b i * K j i * c j) := by
  intro ρ
  have bb (g : Q) : rb C K (obs ρ B g) = g := by
    have key : cut (ρ.comp (LinearMap.mul R Q g)) (ten B C K) = g := by
      rw [cut_left]
      change cut (tr.comp (LinearMap.mul R Q Z)) _ = _
      rw [cut_left, mul_left_comm,coe, ←cut_left,hz]
    refine Eq.trans ?_ key
    change (∑ i, ∑ j, (ρ (B i*g) * K j i) • C j) = _
    simp only [ten,map_sum,map_smul,pureCut,LinearMap.comp_apply,LinearMap.mul_apply',smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm g, mul_comm (K j i)]
  have cc (g : Q) : rc B K (obs ρ C g) = g := by
    apply Function.LeftInverse.injective (show Function.LeftInverse (rb C K) (obs ρ B) from bb)
    funext i
    change ρ (B i * (∑ i', ∑ j, (K j i' * ρ (C j*g)) • B i')) = ρ (B i * g)
    conv_rhs => arg -1; lhs; rw [←bb (B i)]
    simp only [rb,LinearMap.coe_mk,AddHom.coe_mk,obs,Finset.mul_sum,Finset.sum_mul,
      smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm (B i) (B k)]
    ring
  have rb' := rev f hf (obs ρ B) (rb C K) bb
  have rc' := rev f hf (obs ρ C) (rc B K) cc
  have tag (b c : Fin 6 → R) : ρ (rb C K b * rc B K c) = ∑ i, ∑ j, b i * K j i * c j := by
    have h (j : Fin 6) : ρ (C j * rc B K c) = c j := congrFun (rc' c) j
    change ρ ((∑ i, ∑ j, (b i * K j i) • C j) * rc B K c) = _
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,h]
  refine ⟨bb,cc,rb',rc',tag,?_⟩
  rintro g h b c rfl rfl
  exact ⟨by rw [bb,cc],by simpa only [bb,cc] using tag (obs ρ B g) (obs ρ C h)⟩
end LatticeAct

namespace KernelSix
variable {R : Type} [CommRing R]
def ker (H W V L M N : R) : Fin 6 → Fin 6 → R :=
  let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
  let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
  let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
  let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : R) =>
    if p j < q j ∧ p i < q i then a else 0
  let K := fun j i : Fin 6 =>
    -((H+before j i i2 i1 L+before j i i3 i1 M) *
      (W+before j i i1 i2 L+before j i i3 i2 N) *
      (V+before j i i1 i3 M+before j i i2 i3 N))
  K
def denb (x y z : R) : Fin 6 → R := ![x*(x-y)*(y-z)*(z-1),x*(x-z)*(z-y)*(y-1),y*(y-x)*(x-z)*(z-1),y*(y-z)*(z-x)*(x-1),z*(z-x)*(x-y)*(y-1),z*(z-y)*(y-x)*(x-1)]
def denc (u v w : R) : Fin 6 → R := ![u*(u-v)*(v-w),u*(u-w)*(w-v),v*(v-u)*(u-w),v*(v-w)*(w-u),w*(w-u)*(u-v),w*(w-v)*(v-u)]
def del (x y z : R) := x*y*z*(x-y)*(x-z)*(y-z)
def fin (x y z : R) := (x-1)*(y-1)*(z-1)
def dd (x y z h i j l m n : R) : R :=
  let a11 := -h+(y-1)*l+(z-1)*m
  let a22 := -i+(x-1)*l+(z-1)*n
  let a33 := -j+(x-1)*m+(y-1)*n
  let a12 := -(x-1)*l
  let a13 := -(x-1)*m
  let a21 := -(y-1)*l
  let a23 := -(y-1)*n
  let a31 := -(z-1)*m
  let a32 := -(z-1)*n
  let det := a11*(a22*a33-a23*a32)-a12*(a21*a33-a23*a31)+a13*(a21*a32-a22*a31)
  det

lemma expand (H W V L M N : R) (B C : Fin 6 → R) :
    (∑ i : Fin 6, ∑ j : Fin 6, B i * ker H W V L M N j i * C j) = -(
    H*W*V*(B 0+B 1+B 2+B 3+B 4+B 5)*(C 0+C 1+C 2+C 3+C 4+C 5) +
    H*W*M*(B 0+B 1+B 2)*(C 0+C 1+C 2) +
    H*W*N*(B 0+B 2+B 3)*(C 0+C 2+C 3) +
    H*L*V*(B 0+B 1+B 4)*(C 0+C 1+C 4) +
    H*L*M*(B 0+B 1)*(C 0+C 1) +
    H*L*N*(B 0)*(C 0) +
    H*N*V*(B 1+B 4+B 5)*(C 1+C 4+C 5) +
    H*N*M*(B 1)*(C 1) +
    L*W*V*(B 2+B 3+B 5)*(C 2+C 3+C 5) +
    L*W*M*(B 2)*(C 2) +
    L*W*N*(B 2+B 3)*(C 2+C 3) +
    L*N*V*(B 5)*(C 5) +
    M*W*V*(B 3+B 4+B 5)*(C 3+C 4+C 5) +
    M*W*N*(B 3)*(C 3) +
    M*L*V*(B 4)*(C 4) +
    M*N*V*(B 4+B 5)*(C 4+C 5)) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change B 0*(-((H+0+0)*(W+L+0)*(V+M+N)))*C 0+(B 0*(-((H+0+0)*(W+L+0)*(V+M+0)))*C 1+(B 0*(-((H+0+0)*(W+0+0)*(V+M+N)))*C 2+(B 0*(-((H+0+0)*(W+0+0)*(V+0+N)))*C 3+(B 0*(-((H+0+0)*(W+L+0)*(V+0+0)))*C 4+(B 0*(-((H+0+0)*(W+0+0)*(V+0+0)))*C 5))))) + 
    (B 1*(-((H+0+0)*(W+L+0)*(V+M+0)))*C 0+(B 1*(-((H+0+0)*(W+L+N)*(V+M+0)))*C 1+(B 1*(-((H+0+0)*(W+0+0)*(V+M+0)))*C 2+(B 1*(-((H+0+0)*(W+0+0)*(V+0+0)))*C 3+(B 1*(-((H+0+0)*(W+L+N)*(V+0+0)))*C 4+(B 1*(-((H+0+0)*(W+0+N)*(V+0+0)))*C 5))))) + 
    (B 2*(-((H+0+0)*(W+0+0)*(V+M+N)))*C 0+(B 2*(-((H+0+0)*(W+0+0)*(V+M+0)))*C 1+(B 2*(-((H+L+0)*(W+0+0)*(V+M+N)))*C 2+(B 2*(-((H+L+0)*(W+0+0)*(V+0+N)))*C 3+(B 2*(-((H+0+0)*(W+0+0)*(V+0+0)))*C 4+(B 2*(-((H+L+0)*(W+0+0)*(V+0+0)))*C 5))))) + 
    (B 3*(-((H+0+0)*(W+0+0)*(V+0+N)))*C 0+(B 3*(-((H+0+0)*(W+0+0)*(V+0+0)))*C 1+(B 3*(-((H+L+0)*(W+0+0)*(V+0+N)))*C 2+(B 3*(-((H+L+M)*(W+0+0)*(V+0+N)))*C 3+(B 3*(-((H+0+M)*(W+0+0)*(V+0+0)))*C 4+(B 3*(-((H+L+M)*(W+0+0)*(V+0+0)))*C 5))))) + 
    (B 4*(-((H+0+0)*(W+L+0)*(V+0+0)))*C 0+(B 4*(-((H+0+0)*(W+L+N)*(V+0+0)))*C 1+(B 4*(-((H+0+0)*(W+0+0)*(V+0+0)))*C 2+(B 4*(-((H+0+M)*(W+0+0)*(V+0+0)))*C 3+(B 4*(-((H+0+M)*(W+L+N)*(V+0+0)))*C 4+(B 4*(-((H+0+M)*(W+0+N)*(V+0+0)))*C 5))))) + 
    (B 5*(-((H+0+0)*(W+0+0)*(V+0+0)))*C 0+(B 5*(-((H+0+0)*(W+0+N)*(V+0+0)))*C 1+(B 5*(-((H+L+0)*(W+0+0)*(V+0+0)))*C 2+(B 5*(-((H+L+M)*(W+0+0)*(V+0+0)))*C 3+(B 5*(-((H+0+M)*(W+0+N)*(V+0+0)))*C 4+(B 5*(-((H+L+M)*(W+0+N)*(V+0+0)))*C 5)))))))))) = _
  simp only [add_zero]
  ring

lemma expandL (x y z h i j l m n : R) : dd x y z h i j l m n =
      h*i*j*((-1)*(-1)*(-1))+
      h*i*m*((-1)*(-1)*(x-1))+
      h*i*n*((-1)*(-1)*(y-1))+
      h*l*j*((-1)*(x-1)*(-1))+
      h*l*m*((-1)*(x-1)*(x-1))+
      h*l*n*((-1)*(x-1)*(y-1))+
      h*n*j*((-1)*(z-1)*(-1))+
      h*n*m*((-1)*(z-1)*(x-1))+
      l*i*j*((y-1)*(-1)*(-1))+
      l*i*m*((y-1)*(-1)*(x-1))+
      l*i*n*((y-1)*(-1)*(y-1))+
      l*n*j*((y-1)*(z-1)*(-1))+
      m*i*j*((z-1)*(-1)*(-1))+
      m*i*n*((z-1)*(-1)*(y-1))+
      m*l*j*((z-1)*(x-1)*(-1))+
      m*n*j*((z-1)*(z-1)*(-1)) := by
  unfold dd
  ring

lemma ri (v a b : R) (h : IsUnit v) (e : a*b=v) :
    Ring.inverse a * v = b := by
  rw [← e] at h ⊢
  rw [← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left h), one_mul]

lemma treeB (x y z : R) (hu : IsUnit (del x y z * fin x y z)) :
  let B := fun i => Ring.inverse (denb x y z i)
  fin x y z * (x*y*z) * (B 0+B 1+B 2+B 3+B 4+B 5) = -((-1)*(-1)*(-1)) ∧
  fin x y z * (x*y*(z-x)) * (B 0+B 1+B 2) = -((-1)*(-1)*(x-1)) ∧
  fin x y z * (x*y*(z-y)) * (B 0+B 2+B 3) = -((-1)*(-1)*(y-1)) ∧
  fin x y z * (x*(y-x)*z) * (B 0+B 1+B 4) = -((-1)*(x-1)*(-1)) ∧
  fin x y z * (x*(y-x)*(z-x)) * (B 0+B 1) = -((-1)*(x-1)*(x-1)) ∧
  fin x y z * (x*(y-x)*(z-y)) * (B 0) = -((-1)*(x-1)*(y-1)) ∧
  fin x y z * (x*(y-z)*z) * (B 1+B 4+B 5) = -((-1)*(z-1)*(-1)) ∧
  fin x y z * (x*(y-z)*(z-x)) * (B 1) = -((-1)*(z-1)*(x-1)) ∧
  fin x y z * ((x-y)*y*z) * (B 2+B 3+B 5) = -((y-1)*(-1)*(-1)) ∧
  fin x y z * ((x-y)*y*(z-x)) * (B 2) = -((y-1)*(-1)*(x-1)) ∧
  fin x y z * ((x-y)*y*(z-y)) * (B 2+B 3) = -((y-1)*(-1)*(y-1)) ∧
  fin x y z * ((x-y)*(y-z)*z) * (B 5) = -((y-1)*(z-1)*(-1)) ∧
  fin x y z * ((x-z)*y*z) * (B 3+B 4+B 5) = -((z-1)*(-1)*(-1)) ∧
  fin x y z * ((x-z)*y*(z-y)) * (B 3) = -((z-1)*(-1)*(y-1)) ∧
  fin x y z * ((x-z)*(y-x)*z) * (B 4) = -((z-1)*(x-1)*(-1)) ∧
  fin x y z * ((x-z)*(y-z)*z) * (B 4+B 5) = -((z-1)*(z-1)*(-1)) := by
  intro B
  have e0 : B 0 * (del x y z * fin x y z) = y*z*(x-z)*(x-1)*(y-1) :=
    ri _ (x*(x-y)*(y-z)*(z-1)) _ hu (by unfold fin del; ring)
  have e1 : B 1 * (del x y z * fin x y z) = -(y*z*(x-y)*(x-1)*(z-1)) :=
    ri _ (x*(x-z)*(z-y)*(y-1)) _ hu (by unfold fin del; ring)
  have e2 : B 2 * (del x y z * fin x y z) = -(x*z*(y-z)*(y-1)*(x-1)) :=
    ri _ (y*(y-x)*(x-z)*(z-1)) _ hu (by unfold fin del; ring)
  have e3 : B 3 * (del x y z * fin x y z) = x*z*(y-x)*(y-1)*(z-1) :=
    ri _ (y*(y-z)*(z-x)*(x-1)) _ hu (by unfold fin del; ring)
  have e4 : B 4 * (del x y z * fin x y z) = x*y*(z-y)*(z-1)*(x-1) :=
    ri _ (z*(z-x)*(x-y)*(y-1)) _ hu (by unfold fin del; ring)
  have e5 : B 5 * (del x y z * fin x y z) = -(x*y*(z-x)*(z-1)*(y-1)) :=
    ri _ (z*(z-y)*(y-x)*(x-1)) _ hu (by unfold fin del; ring)
  simp only [mul_assoc] at e0 e1 e2 e3 e4 e5
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1,e2,e3,e4,e5]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1,e2]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e2,e3]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1,e4]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e1,e4,e5]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e1]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e2,e3,e5]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e2]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e2,e3]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e5]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e3,e4,e5]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e3]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e4]
    unfold fin del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e4,e5]
    unfold fin del
    ring

lemma treeC (u v w : R) (hu : IsUnit (del u v w)) :
  let C := fun i => Ring.inverse (denc u v w i)
  (u*v*w) * (C 0+C 1+C 2+C 3+C 4+C 5) = 1 ∧
  (u*v*(w-u)) * (C 0+C 1+C 2) = 1 ∧
  (u*v*(w-v)) * (C 0+C 2+C 3) = 1 ∧
  (u*(v-u)*w) * (C 0+C 1+C 4) = 1 ∧
  (u*(v-u)*(w-u)) * (C 0+C 1) = 1 ∧
  (u*(v-u)*(w-v)) * (C 0) = 1 ∧
  (u*(v-w)*w) * (C 1+C 4+C 5) = 1 ∧
  (u*(v-w)*(w-u)) * (C 1) = 1 ∧
  ((u-v)*v*w) * (C 2+C 3+C 5) = 1 ∧
  ((u-v)*v*(w-u)) * (C 2) = 1 ∧
  ((u-v)*v*(w-v)) * (C 2+C 3) = 1 ∧
  ((u-v)*(v-w)*w) * (C 5) = 1 ∧
  ((u-w)*v*w) * (C 3+C 4+C 5) = 1 ∧
  ((u-w)*v*(w-v)) * (C 3) = 1 ∧
  ((u-w)*(v-u)*w) * (C 4) = 1 ∧
  ((u-w)*(v-w)*w) * (C 4+C 5) = 1 := by
  intro C
  have e0 : C 0 * (del u v w) = v*w*(u-w) :=
    ri _ (u*(u-v)*(v-w)) _ hu (by unfold del; ring)
  have e1 : C 1 * (del u v w) = -(v*w*(u-v)) :=
    ri _ (u*(u-w)*(w-v)) _ hu (by unfold del; ring)
  have e2 : C 2 * (del u v w) = -(u*w*(v-w)) :=
    ri _ (v*(v-u)*(u-w)) _ hu (by unfold del; ring)
  have e3 : C 3 * (del u v w) = u*w*(v-u) :=
    ri _ (v*(v-w)*(w-u)) _ hu (by unfold del; ring)
  have e4 : C 4 * (del u v w) = u*v*(w-v) :=
    ri _ (w*(w-u)*(u-v)) _ hu (by unfold del; ring)
  have e5 : C 5 * (del u v w) = -(u*v*(w-u)) :=
    ri _ (w*(w-v)*(v-u)) _ hu (by unfold del; ring)
  simp only [mul_assoc] at e0 e1 e2 e3 e4 e5
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1,e2,e3,e4,e5]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1,e2]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e2,e3]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1,e4]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0,e1]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e0]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e1,e4,e5]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e1]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e2,e3,e5]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e2]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e2,e3]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e5]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e3,e4,e5]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e3]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e4]
    unfold del
    ring
  · apply hu.mul_left_inj.mp
    simp only [add_mul,mul_assoc,e4,e5]
    unfold del
    ring

lemma viaTrees (x y z u v w H W V L M N h i j l m n : R)
    (hx : IsUnit (del x y z * fin x y z)) (hu : IsUnit (del u v w))
    (e0 : h*x*u=H) (e1 : i*y*v=W) (e2 : j*z*w=V)
    (e3 : l*(x-y)*(u-v)=L) (e4 : m*(x-z)*(u-w)=M) (e5 : n*(y-z)*(v-w)=N) :
  let B := fun i => Ring.inverse (denb x y z i)
  let C := fun j => Ring.inverse (denc u v w j)
  fin x y z * (∑ i : Fin 6, ∑ j : Fin 6, B i * ker H W V L M N j i * C j) =
    dd x y z h i j l m n := by
  intro B C
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15⟩ := treeB x y z hx
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15⟩ := treeC u v w hu
  have t0 : fin x y z * (H*W*V*(B 0+B 1+B 2+B 3+B 4+B 5)*(C 0+C 1+C 2+C 3+C 4+C 5)) = -(h*i*j*((-1)*(-1)*(-1))) := by
    rw [← e0,← e1,← e2]
    calc
      _ = h*i*j * (fin x y z * (x*y*z) * (B 0+B 1+B 2+B 3+B 4+B 5)) * ((u*v*w) * (C 0+C 1+C 2+C 3+C 4+C 5)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b0,c0,mul_one]; exact mul_neg _ _
  have t1 : fin x y z * (H*W*M*(B 0+B 1+B 2)*(C 0+C 1+C 2)) = -(h*i*m*((-1)*(-1)*(x-1))) := by
    rw [← e0,← e1,← e4]
    calc
      _ = h*i*m * (fin x y z * (x*y*(z-x)) * (B 0+B 1+B 2)) * ((u*v*(w-u)) * (C 0+C 1+C 2)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b1,c1,mul_one]; exact mul_neg _ _
  have t2 : fin x y z * (H*W*N*(B 0+B 2+B 3)*(C 0+C 2+C 3)) = -(h*i*n*((-1)*(-1)*(y-1))) := by
    rw [← e0,← e1,← e5]
    calc
      _ = h*i*n * (fin x y z * (x*y*(z-y)) * (B 0+B 2+B 3)) * ((u*v*(w-v)) * (C 0+C 2+C 3)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b2,c2,mul_one]; exact mul_neg _ _
  have t3 : fin x y z * (H*L*V*(B 0+B 1+B 4)*(C 0+C 1+C 4)) = -(h*l*j*((-1)*(x-1)*(-1))) := by
    rw [← e0,← e3,← e2]
    calc
      _ = h*l*j * (fin x y z * (x*(y-x)*z) * (B 0+B 1+B 4)) * ((u*(v-u)*w) * (C 0+C 1+C 4)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b3,c3,mul_one]; exact mul_neg _ _
  have t4 : fin x y z * (H*L*M*(B 0+B 1)*(C 0+C 1)) = -(h*l*m*((-1)*(x-1)*(x-1))) := by
    rw [← e0,← e3,← e4]
    calc
      _ = h*l*m * (fin x y z * (x*(y-x)*(z-x)) * (B 0+B 1)) * ((u*(v-u)*(w-u)) * (C 0+C 1)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b4,c4,mul_one]; exact mul_neg _ _
  have t5 : fin x y z * (H*L*N*(B 0)*(C 0)) = -(h*l*n*((-1)*(x-1)*(y-1))) := by
    rw [← e0,← e3,← e5]
    calc
      _ = h*l*n * (fin x y z * (x*(y-x)*(z-y)) * (B 0)) * ((u*(v-u)*(w-v)) * (C 0)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b5,c5,mul_one]; exact mul_neg _ _
  have t6 : fin x y z * (H*N*V*(B 1+B 4+B 5)*(C 1+C 4+C 5)) = -(h*n*j*((-1)*(z-1)*(-1))) := by
    rw [← e0,← e5,← e2]
    calc
      _ = h*n*j * (fin x y z * (x*(y-z)*z) * (B 1+B 4+B 5)) * ((u*(v-w)*w) * (C 1+C 4+C 5)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b6,c6,mul_one]; exact mul_neg _ _
  have t7 : fin x y z * (H*N*M*(B 1)*(C 1)) = -(h*n*m*((-1)*(z-1)*(x-1))) := by
    rw [← e0,← e5,← e4]
    calc
      _ = h*n*m * (fin x y z * (x*(y-z)*(z-x)) * (B 1)) * ((u*(v-w)*(w-u)) * (C 1)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b7,c7,mul_one]; exact mul_neg _ _
  have t8 : fin x y z * (L*W*V*(B 2+B 3+B 5)*(C 2+C 3+C 5)) = -(l*i*j*((y-1)*(-1)*(-1))) := by
    rw [← e3,← e1,← e2]
    calc
      _ = l*i*j * (fin x y z * ((x-y)*y*z) * (B 2+B 3+B 5)) * (((u-v)*v*w) * (C 2+C 3+C 5)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b8,c8,mul_one]; exact mul_neg _ _
  have t9 : fin x y z * (L*W*M*(B 2)*(C 2)) = -(l*i*m*((y-1)*(-1)*(x-1))) := by
    rw [← e3,← e1,← e4]
    calc
      _ = l*i*m * (fin x y z * ((x-y)*y*(z-x)) * (B 2)) * (((u-v)*v*(w-u)) * (C 2)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b9,c9,mul_one]; exact mul_neg _ _
  have t10 : fin x y z * (L*W*N*(B 2+B 3)*(C 2+C 3)) = -(l*i*n*((y-1)*(-1)*(y-1))) := by
    rw [← e3,← e1,← e5]
    calc
      _ = l*i*n * (fin x y z * ((x-y)*y*(z-y)) * (B 2+B 3)) * (((u-v)*v*(w-v)) * (C 2+C 3)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b10,c10,mul_one]; exact mul_neg _ _
  have t11 : fin x y z * (L*N*V*(B 5)*(C 5)) = -(l*n*j*((y-1)*(z-1)*(-1))) := by
    rw [← e3,← e5,← e2]
    calc
      _ = l*n*j * (fin x y z * ((x-y)*(y-z)*z) * (B 5)) * (((u-v)*(v-w)*w) * (C 5)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b11,c11,mul_one]; exact mul_neg _ _
  have t12 : fin x y z * (M*W*V*(B 3+B 4+B 5)*(C 3+C 4+C 5)) = -(m*i*j*((z-1)*(-1)*(-1))) := by
    rw [← e4,← e1,← e2]
    calc
      _ = m*i*j * (fin x y z * ((x-z)*y*z) * (B 3+B 4+B 5)) * (((u-w)*v*w) * (C 3+C 4+C 5)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b12,c12,mul_one]; exact mul_neg _ _
  have t13 : fin x y z * (M*W*N*(B 3)*(C 3)) = -(m*i*n*((z-1)*(-1)*(y-1))) := by
    rw [← e4,← e1,← e5]
    calc
      _ = m*i*n * (fin x y z * ((x-z)*y*(z-y)) * (B 3)) * (((u-w)*v*(w-v)) * (C 3)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b13,c13,mul_one]; exact mul_neg _ _
  have t14 : fin x y z * (M*L*V*(B 4)*(C 4)) = -(m*l*j*((z-1)*(x-1)*(-1))) := by
    rw [← e4,← e3,← e2]
    calc
      _ = m*l*j * (fin x y z * ((x-z)*(y-x)*z) * (B 4)) * (((u-w)*(v-u)*w) * (C 4)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b14,c14,mul_one]; exact mul_neg _ _
  have t15 : fin x y z * (M*N*V*(B 4+B 5)*(C 4+C 5)) = -(m*n*j*((z-1)*(z-1)*(-1))) := by
    rw [← e4,← e5,← e2]
    calc
      _ = m*n*j * (fin x y z * ((x-z)*(y-z)*z) * (B 4+B 5)) * (((u-w)*(v-w)*w) * (C 4+C 5)) := by ring
      _ = _ := by dsimp only [B,C]; rw [b15,c15,mul_one]; exact mul_neg _ _
  have dist (a b : R) : fin x y z * (a+b) = fin x y z*a + fin x y z*b := mul_add _ _ _
  rw [expand,expandL,mul_neg]
  simp only [dist,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,← neg_add,neg_neg]

lemma makeEdges (x y z u v w H W V L M N : R)
    (hx : IsUnit (del x y z * fin x y z)) (hu : IsUnit (del u v w)) :
    IsUnit ((x-y)*(x-z)*(y-z)) ∧
    ∃ h i j l m n : R, h*x*u=H ∧ i*y*v=W ∧ j*z*w=V ∧
      l*(x-y)*(u-v)=L ∧ m*(x-z)*(u-w)=M ∧ n*(y-z)*(v-w)=N := by
  have aux (a b c : R) (ha : IsUnit a) (hb : IsUnit b) : ∃ d : R, d*a*b=c := by
    refine ⟨c*Ring.inverse (a*b),?_⟩
    rw [mul_assoc _ a b,mul_assoc, Ring.inverse_mul_cancel _ (ha.mul hb),mul_one]
  have parts (a b c : R) (h : IsUnit (del a b c)) :
      IsUnit a ∧ IsUnit b ∧ IsUnit c ∧ IsUnit (a-b) ∧ IsUnit (a-c) ∧ IsUnit (b-c) := by
    unfold del at h
    have k := isUnit_of_mul_isUnit_left h
    have j := isUnit_of_mul_isUnit_left k
    have i := isUnit_of_mul_isUnit_left j
    have v := isUnit_of_mul_isUnit_left i
    exact ⟨isUnit_of_mul_isUnit_left v,isUnit_of_mul_isUnit_right v,isUnit_of_mul_isUnit_right i,
      isUnit_of_mul_isUnit_right j,isUnit_of_mul_isUnit_right k,isUnit_of_mul_isUnit_right h⟩
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := parts x y z (isUnit_of_mul_isUnit_left hx)
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := parts u v w hu
  obtain ⟨h,h0⟩ := aux _ _ H s1 r1
  obtain ⟨i,i0⟩ := aux _ _ W s2 r2
  obtain ⟨j,j0⟩ := aux _ _ V s3 r3
  obtain ⟨l,l0⟩ := aux _ _ L s4 r4
  obtain ⟨m,m0⟩ := aux _ _ M s5 r5
  obtain ⟨n,n0⟩ := aux _ _ N s6 r6
  exact ⟨(s4.mul s5).mul s6,h,i,j,l,m,n,h0,i0,j0,l0,m0,n0⟩

end KernelSix
open KernelSix
lemma pointWithPaths :
    Conway.Targets.sixPointGradientBezout → LatticeAct.pointIdentity := by
  unfold Conway.Targets.sixPointGradientBezout LatticeAct.pointIdentity
  intro gr R _ x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k ar au av aw ah e1 e2 e3 d1 d2 d3 unit uj hx hu
    hp hq hr hs hd ht ha hb' hc' he hk
  obtain ⟨hx',h,i,j,l,m,n,mh,mi,mj,ml,mm,mn⟩ := makeEdges x y z u v w H W V (E-A-B) (F-A-C0) (G-B-C0) hx hu
  have gt := gr R x y z u v w A B C0 D E F G P Q S U V W H p q r s d t a b c e k ar au av aw ah e1 e2 e3 d1 d2 d3 unit uj hx' hu
    hp hq hr hs hd ht ha hb' hc' he hk h i j l m n mh mi mj ml mm mn
  have f := viaTrees x y z u v w H W V (E-A-B) (F-A-C0) (G-B-C0) h i j l m n hx hu mh mi mj ml mm mn
  have rw1 (f g : R) (h : fin x y z * f = g) :
      C0 * (del x y z * fin x y z * f) = C0 * (del x y z * g) := by rw [mul_assoc (del x y z), h]
  exact (rw1 _ _ f).trans gt


namespace KernelSix
open Polynomial TensorProduct
open scoped TensorProduct
variable {R Q T : Type} [CommRing R] [CommRing Q] [CommRing T] [Algebra R Q]

lemma mkunit (a b : Q) (h : IsUnit (a*b)) : IsUnit a := isUnit_of_mul_isUnit_left h
lemma denUnits (x y z : Q) (hv : IsUnit (del x y z * fin x y z)) :
    (∀ i, IsUnit (denb x y z i)) ∧ (∀ i, IsUnit (denc x y z i)) := by
  have hs (a b v : Q) (ha : IsUnit v) (e : a*b=v) : IsUnit a :=
    mkunit a b (e.symm ▸ ha)
  have hl := isUnit_of_mul_isUnit_left hv
  unfold del fin at hv
  unfold del at hl
  constructor
  · intro i
    fin_cases i
    · exact hs (x*(x-y)*(y-z)*(z-1)) (y*z*(x-z)*(x-1)*(y-1)) _ hv (by ring)
    · exact hs (x*(x-z)*(z-y)*(y-1)) (-(y*z*(x-y)*(x-1)*(z-1))) _ hv (by ring)
    · exact hs (y*(y-x)*(x-z)*(z-1)) (-(x*z*(y-z)*(y-1)*(x-1))) _ hv (by ring)
    · exact hs (y*(y-z)*(z-x)*(x-1)) (x*z*(y-x)*(y-1)*(z-1)) _ hv (by ring)
    · exact hs (z*(z-x)*(x-y)*(y-1)) (x*y*(z-y)*(z-1)*(x-1)) _ hv (by ring)
    · exact hs (z*(z-y)*(y-x)*(x-1)) (-(x*y*(z-x)*(z-1)*(y-1))) _ hv (by ring)
  · intro i
    fin_cases i
    · exact hs (x*(x-y)*(y-z)) (y*z*(x-z)) _ hl (by ring)
    · exact hs (x*(x-z)*(z-y)) (-(y*z*(x-y))) _ hl (by ring)
    · exact hs (y*(y-x)*(x-z)) (-(x*z*(y-z))) _ hl (by ring)
    · exact hs (y*(y-z)*(z-x)) (x*z*(y-x)) _ hl (by ring)
    · exact hs (z*(z-x)*(x-y)) (x*y*(z-y)) _ hl (by ring)
    · exact hs (z*(z-y)*(y-x)) (-(x*y*(z-x))) _ hl (by ring)
lemma invmap (f : Q →+* T) (a : Q) (ha : IsUnit a) :
    Ring.inverse (f a) = f (Ring.inverse a) := by
  apply (ha.map f).mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ (ha.map f),←map_mul,Ring.mul_inverse_cancel _ ha,map_one]
lemma mapB (f : Q →+* T) (x y z : Q) (i : Fin 6) :
    denb (f x) (f y) (f z) i=f (denb x y z i) := by
  fin_cases i <;> simp [denb]
lemma mapC (f : Q →+* T) (x y z : Q) (i : Fin 6) :
    denc (f x) (f y) (f z) i=f (denc x y z i) := by
  fin_cases i <;> simp [denc]
lemma mapK (f : R →+* T) (H W V L M N : R) (i j : Fin 6) :
    ker (f H) (f W) (f V) (f L) (f M) (f N) j i = f (ker H W V L M N j i) := by
  simp only [ker,map_mul,map_neg,map_add,apply_ite f,map_zero]
lemma liftword (x y z : Q) (H W V L M N : R) (hv : IsUnit (del x y z * fin x y z)) :
  let i := algebraMap R (Q ⊗[R] Q)
  let l : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeLeft
  let h : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeRight
  (∑ a : Fin 6, ∑ b : Fin 6, Ring.inverse (denb (l x) (l y) (l z) a) *
    ker (i H) (i W) (i V) (i L) (i M) (i N) b a *
    Ring.inverse (denc (h x) (h y) (h z) b)) =
  LatticeAct.ten (fun a => Ring.inverse (denb x y z a)) (fun b => Ring.inverse (denc x y z b)) (ker H W V L M N) := by
  intro i l h
  obtain ⟨hb,hc⟩ := denUnits x y z hv
  unfold LatticeAct.ten
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have mb : Ring.inverse (denb (l x) (l y) (l z) a) = l (Ring.inverse (denb x y z a)) :=
    (congrArg Ring.inverse (mapB l.toRingHom x y z a)).trans (invmap _ _ (hb a))
  have mc : Ring.inverse (denc (h x) (h y) (h z) b) = h (Ring.inverse (denc x y z b)) :=
    (congrArg Ring.inverse (mapC h.toRingHom x y z b)).trans (invmap _ _ (hc b))
  rw [mb,mc,mapK]
  have ht (v w : Q) : l v * h w = v ⊗ₜ[R] w := by
    change (v ⊗ₜ[R] (1:Q)) * ((1:Q) ⊗ₜ[R] w) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  rw [Algebra.smul_def,←ht,mul_comm _ (i _),mul_assoc]

def bden (x y z : Q) : Fin 6 → Q := fun a => Ring.inverse (denb x y z a)
def cden (x y z : Q) : Fin 6 → Q := fun a => Ring.inverse (denc x y z a)
def diag (x y : Q) (p q r s t a b c e : R) : Q ⊗[R] Q :=
  let i := algebraMap R (Q ⊗[R] Q)
  let l : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeLeft
  let h : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeRight
  ((l x)^2 + l x*h x + (h x)^2 - i a*(l x+h x) - i c -
    (i t*(l x+h x)+i b)*l y) * (l y+h y-i q*h x-i s) -
    (i t*(h x)^2+i b*h x+i e)*(i p*(l x+h x)+i q*l y+i r)
lemma geo (htens : LatticeAct.pointIdentity) (x y z : Q) (A B C0 D E F G P M S U V W H p q r s d t a b c e k : R)
    (h0 : E+F+G+P+M+S=2*(A+B+C0+D))
    (h1 : U=E+F+G-(A+B+C0))
    (h2 : V=E+P+M-(A+B+D))
    (h3 : W=F+P+S-(A+C0+D))
    (h4 : H=G+M+S-(B+C0+D))
    (h11 : IsUnit (B*G*C0))
    (h12 : IsUnit (A*B*U*F))
    (h15 : B*G*p= -A*F)
    (h16 : B*G*q=C0*E-B*F-A*G)
    (h17 : B*G*r=C0*P-D*F-A*S)
    (h18 : B*G*s=C0*M-D*G-B*S)
    (h19 : B*G*d= -D*S)
    (h20 : A*F*t=C0*E-B*F)
    (h21 : A*B*U*F*a=A*B*G*W+B*U*(C0*P-D*F-A*S)-B*H*A*F)
    (h22 : A*B*U*F*b=B*G*(B*W+U*D+H*A-C0*V)+B*(U*(C0*M-D*G-B*S)+H*(C0*E-B*F-A*G)))
    (h23 : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C0*P-D*F-A*S))
    (h24 : A*B*U*F*e=B*G*H*D+B*H*(C0*M-D*G-B*S))
    (h25 : A*B*U*F*k= -B*H*D*S)
    (e1 : A • x+B • y+C0 • z+D • (1:Q)=0)
    (e2 : E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z=0)
    (e3 : U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0)
    (hv : IsUnit (del x y z * fin x y z)) :
    LatticeAct.L (R:=R) ((C0 * Ring.inverse (A*B*U*F)) • (del x y z*fin x y z)) *
      LatticeAct.ten (bden x y z) (cden x y z) (ker H W V (E-A-B) (F-A-C0) (G-B-C0)) =
    diag x y p q r s t a b c e := by
  let ι := algebraMap R (Q ⊗[R] Q)
  let l : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeLeft
  let r' : Q →ₐ[R] (Q ⊗[R] Q) := Algebra.TensorProduct.includeRight
  have hyp (ν : Q →ₐ[R] (Q ⊗[R] Q)) :
      (ι A)*(ν x)+(ι B)*(ν y)+(ι C0)*(ν z)+(ι D)=0 ∧
      (ι E)*((ν x)*(ν y))+(ι F)*((ν x)*(ν z))+(ι G)*((ν y)*(ν z))+(ι P)*(ν x)+(ι M)*(ν y)+(ι S)*(ν z)=0 ∧
      (ι U)*((ν x)*(ν y)*(ν z))+(ι V)*((ν x)*(ν y))+(ι W)*((ν x)*(ν z))+(ι H)*((ν y)*(ν z))=0 := by
    simp only [Algebra.smul_def,mul_one] at e1 e2 e3
    exact ⟨by simpa only [map_zero,map_add,map_mul,ν.commutes,ι] using congrArg ν e1,
      by simpa only [map_zero,map_add,map_mul,ν.commutes,ι] using congrArg ν e2,
      by simpa only [map_zero,map_add,map_mul,ν.commutes,ι] using congrArg ν e3⟩
  obtain ⟨hl1,hl2,hl3⟩ := hyp l
  obtain ⟨hr1,hr2,hr3⟩ := hyp r'
  have hu := isUnit_of_mul_isUnit_left hv
  unfold LatticeAct.pointIdentity at htens
  have res := htens (Q ⊗[R] Q) (l x) (l y) (l z) (r' x) (r' y) (r' z)
    (ι A) (ι B) (ι C0) (ι D) (ι E) (ι F) (ι G) (ι P) (ι M) (ι S) (ι U) (ι V) (ι W) (ι H) (ι p) (ι q) (ι r) (ι s) (ι d) (ι t) (ι a) (ι b) (ι c) (ι e) (ι k)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h0)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h1)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h2)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h3)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h4)
    hr1
    hr2
    hr3
    hl1
    hl2
    hl3
    (by simpa only [map_mul] using h11.map ι)
    (by simpa only [map_mul] using h12.map ι)
    (by simpa only [del,fin,map_mul,map_sub,map_one] using hv.map l)
    (by simpa only [del,fin,map_mul,map_sub,map_one] using hu.map r')
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h15)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h16)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h17)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h18)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h19)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h20)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h21)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h22)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h23)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h24)
    (by simpa only [map_sub,map_mul,map_neg,map_add,map_ofNat] using congrArg ι h25)
  change ι C0 * ((del (l x) (l y) (l z) * fin (l x) (l y) (l z)) *
    (∑ a : Fin 6, ∑ b : Fin 6, Ring.inverse (denb (l x) (l y) (l z) a) *
    ker (ι H) (ι W) (ι V) (ι E-ι A-ι B) (ι F-ι A-ι C0) (ι G-ι B-ι C0) b a *
    Ring.inverse (denc (r' x) (r' y) (r' z) b))) =
    ι A*ι B*ι U*ι F * diag x y p q r s t a b c e at res
  have ww := liftword x y z H W V (E-A-B) (F-A-C0) (G-B-C0) hv
  change (∑ a : Fin 6, ∑ b : Fin 6, Ring.inverse (denb (l x) (l y) (l z) a) *
    ker (ι H) (ι W) (ι V) (ι (E-A-B)) (ι (F-A-C0)) (ι (G-B-C0)) b a *
    Ring.inverse (denc (r' x) (r' y) (r' z) b)) =
    LatticeAct.ten (bden x y z) (cden x y z) (ker H W V (E-A-B) (F-A-C0) (G-B-C0)) at ww
  simp only [map_sub] at ww
  have vmap : del (l x) (l y) (l z) * fin (l x) (l y) (l z) = l (del x y z*fin x y z) :=
    by simp only [del,fin,map_mul,map_sub,map_one]
  rw [ww,vmap,← map_mul,← map_mul,← map_mul] at res
  rw [Algebra.smul_def]
  change l (algebraMap R Q (C0*Ring.inverse (A*B*U*F)) * _) * _ = _
  rw [map_mul,l.commutes]
  change ι (C0*Ring.inverse (A*B*U*F)) * l _ * _ = _
  rw [map_mul, mul_comm (ι C0),mul_assoc,mul_assoc]
  rw [res,← mul_assoc,← map_mul,Ring.inverse_mul_cancel _ h12,map_one,one_mul]

end KernelSix

open KernelSix
namespace SixRead
variable {R Q : Type} [CommRing R] [CommRing Q] [Algebra R Q]
lemma coord (F J : R[X][X])
    (nf : ∀ h : R[X][X], ∃! z : R[X] × R[X],
      z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧
        ∃ m n : R[X][X], h = C z.1 + C z.2 * X + F*m + J*n)
    (j : (R[X][X] ⧸ Ideal.span ({F,J} : Set R[X][X])) ≃ₐ[R] Q) :
    ∃ f : Q →ₗ[R] (Fin 6 → R), Function.Surjective f := by
  classical
  let I := Ideal.span ({F,J} : Set R[X][X])
  let π := j.toAlgHom.comp (Ideal.Quotient.mkₐ R I)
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
  let tr : Q →ₗ[R] (R[X] × R[X]) :=
    { toFun := f
      map_add' := by
        intro x y
        rw [rule (x+y) ((f x).1 + (f y).1) ((f x).2 + (f y).2)
          (natDegree_add_le_of_degree_le (hf x).1 (hf y).1)
          (natDegree_add_le_of_degree_le (hf x).2.1 (hf y).2.1) (by
            have hx := (hf x).2.2
            have hy := (hf y).2.2
            simp only [map_add, add_mul] at hx hy ⊢
            linear_combination hx + hy)]
        rfl
      map_smul' := by
        intro l x
        rw [rule (l • x) (C l * (f x).1) (C l * (f x).2)
          ((natDegree_C_mul_le ..).trans (hf x).1)
          ((natDegree_C_mul_le ..).trans (hf x).2.1) (by
            rw [map_mul,map_mul,mul_assoc,← mul_add,map_mul,←(hf x).2.2,Algebra.smul_def]
            change _ = π (algebraMap R (R[X][X]) l) * x
            rw [AlgHom.commutes])]
        exact Prod.ext (by simp [smul_eq_C_mul]) (by simp [smul_eq_C_mul]) }
  let pick : (R[X] × R[X]) →ₗ[R] Fin 6 → R :=
    { toFun := fun a => ![a.1.coeff 0, a.1.coeff 1, a.1.coeff 2, a.2.coeff 0, a.2.coeff 1, a.2.coeff 2]
      map_add' := by intro x y; ext i; fin_cases i <;> simp
      map_smul' := by intro x y; ext i; fin_cases i <;> simp }
  refine ⟨pick.comp tr, fun z => ?_⟩
  let low (a b c : R) : R[X] := C a + C b*X + C c*X^2
  have bound (a b c : R) : (low a b c).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans
        (natDegree_X_le.trans (by decide))))
      ((natDegree_C_mul_le ..).trans (natDegree_X_pow_le _))
  let v := low (z 0) (z 1) (z 2)
  let w := low (z 3) (z 4) (z 5)
  refine ⟨π (C v + C w * X), ?_⟩
  change pick (f _) = z
  rw [val v w (bound ..) (bound ..)]
  ext i
  fin_cases i <;> simp [pick, v, w, low, coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]


lemma triUnit (x y z A B C D E F G P M S U V W H : Q)
    (d : IsUnit D) (q : IsUnit M) (s : IsUnit S) (h : IsUnit H)
    (e1 : A*x+B*y+C*z+D=0)
    (e2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z=0)
    (e3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) : IsUnit x := by
  have yz : x ∣ y*z := h.dvd_mul_left.mp ⟨-(U*y*z+V*y+W*z),by linear_combination e3⟩
  obtain ⟨a,ha⟩ := yz
  have mix : x ∣ M*y+S*z := ⟨-(E*y+F*z+G*a+P),by linear_combination e2-G*ha⟩
  obtain ⟨b,hb⟩ := mix
  have yy : x ∣ y*y := q.dvd_mul_left.mp ⟨b*y-S*a,by linear_combination y*hb-S*ha⟩
  have zz : x ∣ z*z := s.dvd_mul_left.mp ⟨b*z-M*a,by linear_combination z*hb-M*ha⟩
  obtain ⟨c,hc⟩ := yy
  obtain ⟨e,he⟩ := zz
  have dd : x ∣ D*D := by
    refine ⟨-A*(D-B*y-C*z)+B^2*c+C^2*e+2*B*C*a,?_⟩
    linear_combination (D-B*y-C*z)*e1+B^2*hc+C^2*he+2*B*C*ha
  exact isUnit_of_dvd_unit dd (d.mul d)

lemma weightUnit (x y z A B C D E F G P M S U V W H : Q)
    (d : IsUnit (A+B+C+D)) (p : IsUnit (P+E+F-2*A)) (q : IsUnit (M+E+G-2*B)) (s : IsUnit (S+F+G-2*C))
    (v : IsUnit (U+V-E)) (w : IsUnit (U+W-F)) (h : IsUnit (U+H-G))
    (c2 : E+F+G+P+M+S=2*(A+B+C+D)) (c3 : U+V+W+H=A+B+C+D)
    (cx : U+V+W-E-F-P+A=0) (cy : U+V+H-E-G-M+B=0) (cz : U+W+H-F-G-S+C=0)
    (e1 : A*x+B*y+C*z+D=0)
    (e2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z=0)
    (e3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) :
    IsUnit ((x-1)*(y-1)*(z-1)) := by
  let X := x-1
  let Y := y-1
  let Z := z-1
  have a1 : A*X+B*Y+C*Z+(A+B+C+D)=0 := by dsimp [X,Y,Z]; linear_combination e1
  have a2 : E*(X*Y)+F*(X*Z)+G*(Y*Z)+(P+E+F-2*A)*X+(M+E+G-2*B)*Y+(S+F+G-2*C)*Z=0 := by
    dsimp [X,Y,Z]
    linear_combination e2-2*e1-c2
  have a3 : U*(X*Y*Z)+(U+V-E)*(X*Y)+(U+W-F)*(X*Z)+(U+H-G)*(Y*Z)=0 := by
    dsimp [X,Y,Z]
    linear_combination e3-e2+e1-c3+c2-(x-1)*cx-(y-1)*cy-(z-1)*cz
  refine IsUnit.mul (IsUnit.mul (triUnit X Y Z A B C _ E F G _ _ _ U _ _ _ d q s h a1 a2 a3) ?_) ?_
  · exact triUnit Y Z X B C A _ G E F (M+E+G-2*B) _ _ U (U+H-G) (U+V-E) (U+W-F) d s p w
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
  · exact triUnit Z X Y C A B _ F G E (S+F+G-2*C) _ _ U (U+W-F) (U+H-G) (U+V-E) d p q v
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)

lemma polyRows (x y z A B C D E F G P M S U V W H p q r s d t a b c e k : Q)
    (hc : IsUnit C) (hb : IsUnit B) (hg : IsUnit G)
    (hp : B*G*p= -A*F) (hq : B*G*q=C*E-B*F-A*G)
    (hr : B*G*r=C*P-D*F-A*S) (hs : B*G*s=C*M-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*B*U*F*t=B*G*U*A+B*U*(C*E-B*F-A*G))
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F)
    (hb' : A*B*U*F*b=B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*M-D*G-B*S)+H*(C*E-B*F-A*G)))
    (hc' : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C*M-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)
    (l : A*x+B*y+C*z+D=0)
    (f : y^2 - (p*x^2+r*x+d+(q*x+s)*y)=0)
    (g : x^3-(a*x^2+c*x+k)-(t*x^2+b*x+e)*y=0) :
    E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z=0 ∧
    U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0 := by
  have y2 : B*G*y^2 - (-A*F*x^2+(C*P-D*F-A*S)*x-D*S+
      ((C*E-B*F-A*G)*x+(C*M-D*G-B*S))*y) = 0 := by
    linear_combination B*G*f+x^2*hp+x*hr+hd+x*y*hq+y*hs
  constructor
  · apply hc.mul_right_inj.mp
    linear_combination (F*x+G*y+S)*l-y2
  · apply ((hb.mul hg).mul hc).mul_right_inj.mp
    linear_combination B*G*(U*x*y+W*x+H*y)*l-B*(U*x+H)*y2+
      A*B*U*F*g+x^2*ha+x*hc'+hk+x^2*y*ht+x*y*hb'+y*he

lemma unitCalc (A B E C G F t p q : R) (hG : IsUnit G)
    (hp : B*G*p= -A*F) (hq : B*G*q=C*E-B*F-A*G) (ht : A*F*t=C*E-B*F) :
    B*F*(1-t*(p*t+q))=C*E := by
  have rel : B*(p*t+q)+A=0 := by
    apply hG.mul_right_inj.mp
    linear_combination t*hp+hq-ht
  linear_combination -t*F*rel+ht

lemma pairUnit (x y z A B C D E F G P M S U V W H : Q)
    (hx : IsUnit x) (hx' : IsUnit (x-1))
    (hp : IsUnit (A+B-E))
    (hsep : IsUnit (D*U-(A+B+C)*(V+W+H)))
    (cu : U-E-F-G+A+B+C=0)
    (cv : V-E-P-M+A+B+D=0)
    (cw : W+H-S-A-B+E=0)
    (e1 : A*x+B*y+C*z+D=0)
    (e2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z=0)
    (e3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0) :
    IsUnit (x-y) := by
  have hz : x-y ∣ x-z := ((hx.mul hx').mul hp).dvd_mul_left.mp (by
    refine ⟨B*x^2-E*x^2-G*x*z-M*x+U*x*z+V*x+H*z, ?_⟩
    linear_combination x^2*e1-x*e2+e3-x^2*z*cu-x^2*cv-x*z*cw)
  obtain ⟨l,hl⟩ := hz
  have hd : x-y ∣ (A+B+C)*x+D := ⟨B+C*l,by linear_combination e1+C*hl⟩
  have hu : x-y ∣ U*x+(V+W+H) := (hx.mul hx).dvd_mul_left.mp (by
    refine ⟨U*x*z+V*x+H*z+l*(U*x*x+W*x+H*x),?_⟩
    linear_combination e3+(U*x*x+W*x+H*x)*hl)
  obtain ⟨v,hv⟩ := hd
  obtain ⟨w,hw⟩ := hu
  apply isUnit_of_dvd_unit _ hsep
  exact ⟨U*v-(A+B+C)*w,by linear_combination U*hv-(A+B+C)*hw⟩

lemma allFactors (x y z A B C D E F G P M S U V W H : Q)
    (d : IsUnit D) (p : IsUnit P) (m : IsUnit M) (s : IsUnit S)
    (v : IsUnit V) (w : IsUnit W) (h : IsUnit H)
    (hxy : IsUnit (A+B-E)) (hxz : IsUnit (A+C-F)) (hyz : IsUnit (B+C-G))
    (hsep : IsUnit (D*U-(A+B+C)*(V+W+H)))
    (c2 : E+F+G+P+M+S=2*(A+B+C+D)) (c3 : U+V+W+H=A+B+C+D)
    (cx : U+V+W-E-F-P+A=0) (cy : U+V+H-E-G-M+B=0) (cz : U+W+H-F-G-S+C=0)
    (e1 : A*x+B*y+C*z+D=0)
    (e2 : E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z=0)
    (e3 : U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)=0)
    (hw : IsUnit ((x-1)*(y-1)*(z-1))) :
    IsUnit (x*y*z*((x-1)*(y-1)*(z-1))*(x-y)*(x-z)*(y-z)) := by
  have hx := triUnit x y z A B C D E F G P M S U V W H d m s h e1 e2 e3
  have hy := triUnit y x z B A C D E G F M P S U V H W d p s w
    (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  have hz := triUnit z x y C A B D F G E S P M U W H V d p m v
    (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  have hx' := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hw)
  have hy' := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hw)
  have cu : U-E-F-G+A+B+C=0 := by linear_combination cx+cy+cz-2*c3+c2
  refine (((((hx.mul hy).mul hz).mul hw).mul ?_).mul ?_).mul ?_
  · apply pairUnit x y z A B C D E F G P M S U V W H hx hx' hxy hsep cu _ _ e1 e2 e3
    · linear_combination cx+cy-cu-c3
    · linear_combination cz-cu
  · apply pairUnit x z y A C B D F E G P S M U W V H hx hx' hxz
      (by rw [show A+C+B=A+B+C by ring, show W+V+H=V+W+H by ring]; exact hsep)
      (by linear_combination cu) _ _ (by linear_combination e1)
      (by linear_combination e2) (by linear_combination e3)
    · linear_combination cx+cz-cu-c3
    · linear_combination cy-cu
  · apply pairUnit y z x B C A D G E F M S P U H V W hy hy' hyz
      (by rw [show B+C+A=A+B+C by ring, show H+V+W=V+W+H by ring]; exact hsep)
      (by linear_combination cu) _ _ (by linear_combination e1)
      (by linear_combination e2) (by linear_combination e3)
    · linear_combination cy+cz-cu-c3
    · linear_combination cx-cu

lemma polycollect (x y z : Q) (A B C D E F G P M S U V W H p q r s d t a b c e k : R)
    (hC : IsUnit C) (hB : IsUnit B) (hG : IsUnit G)
    (hp : B*G*p= -A*F) (hq : B*G*q=C*E-B*F-A*G)
    (hr : B*G*r=C*P-D*F-A*S) (hs : B*G*s=C*M-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*F*t=C*E-B*F)
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F)
    (hb : A*B*U*F*b=B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*M-D*G-B*S)+H*(C*E-B*F-A*G)))
    (hc : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C*M-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)
    (hD : IsUnit D) (hP : IsUnit P) (hM : IsUnit M) (hS : IsUnit S)
    (hV : IsUnit V) (hW : IsUnit W) (hH : IsUnit H)
    (hxy : IsUnit (A+B-E)) (hxz : IsUnit (A+C-F)) (hyz : IsUnit (B+C-G))
    (hsep : IsUnit (D*U-(A+B+C)*(V+W+H)))
    (hd' : IsUnit (A+B+C+D)) (hp' : IsUnit (P+E+F-2*A)) (hq' : IsUnit (M+E+G-2*B)) (hs' : IsUnit (S+F+G-2*C))
    (hv' : IsUnit (U+V-E)) (hw' : IsUnit (U+W-F)) (hh' : IsUnit (U+H-G))
    (c2 : E+F+G+P+M+S=2*(A+B+C+D)) (c3 : U+V+W+H=A+B+C+D)
    (cx : U+V+W-E-F-P+A=0) (cy : U+V+H-E-G-M+B=0) (cz : U+W+H-F-G-S+C=0) :
    let m := algebraMap R Q
    A • x + B • y + C • z + D • (1:Q)=0 →
    y^2 - (m p*x^2+m r*x+m d+(m q*x+m s)*y)=0 →
    x^3-(m a*x^2+m c*x+m k)-(m t*x^2+m b*x+m e)*y=0 →
    E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z=0 ∧
    U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0 ∧ IsUnit ((x-1)*(y-1)*(z-1)) ∧
    IsUnit (x*y*z*((x-1)*(y-1)*(z-1))*(x-y)*(x-z)*(y-z)) := by
  intro m e1 hf hg
  have e1' := e1
  simp only [Algebra.smul_def,mul_one] at e1'
  have ht' : A*B*U*F*t=B*G*U*A+B*U*(C*E-B*F-A*G) := by linear_combination B*U*ht
  obtain ⟨e2',e3'⟩ := polyRows x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G) (m P) (m M)
    (m S) (m U) (m V) (m W) (m H) (m p) (m q) (m r) (m s) (m d) (m t) (m a) (m b) (m c) (m e) (m k)
    (hC.map m) (hB.map m) (hG.map m)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hp)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hq)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hr)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hs)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hd)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m ht')
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m ha)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hb)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hc)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m he)
    (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hk)
    e1' hf hg
  have e2 : E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z = 0 := by
    simp only [Algebra.smul_def]; exact e2'
  have e3 : U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z) = 0 := by
    simp only [Algebra.smul_def]; exact e3'
  have hw : IsUnit ((x-1)*(y-1)*(z-1)) :=
    weightUnit x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G) (m P) (m M) (m S)
      (m U) (m V) (m W) (m H)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hd'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hp'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hq'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hs'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hv'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hw'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hh'.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c2)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c3)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cx)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cy)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cz)
      e1' e2' e3'
  refine ⟨e2,e3,hw,?_⟩
  exact allFactors x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G) (m P) (m M) (m S)
      (m U) (m V) (m W) (m H)
      (hD.map m) (hP.map m) (hM.map m) (hS.map m) (hV.map m) (hW.map m) (hH.map m)
      (by simpa only [map_sub,map_add,map_mul] using hxy.map m)
      (by simpa only [map_sub,map_add,map_mul] using hxz.map m)
      (by simpa only [map_sub,map_add,map_mul] using hyz.map m)
      (by simpa only [map_sub,map_add,map_mul] using hsep.map m)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c2)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c3)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cx)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cy)
      (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cz)
      e1' e2' e3' hw

lemma eqns (x y z A B C D E F G P M S U V W H p q r s d t a b c e k : Q)
    (ha1 : IsUnit A) (hf1 : IsUnit F) (hu1 : IsUnit U) (hc : IsUnit C) (hb : IsUnit B) (hg : IsUnit G)
    (hp : B*G*p= -A*F) (hq : B*G*q=C*E-B*F-A*G)
    (hr : B*G*r=C*P-D*F-A*S) (hs : B*G*s=C*M-D*G-B*S) (hd : B*G*d= -D*S)
    (ht : A*B*U*F*t=B*G*U*A+B*U*(C*E-B*F-A*G))
    (ha : A*B*U*F*a=A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F)
    (hb' : A*B*U*F*b=B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*M-D*G-B*S)+H*(C*E-B*F-A*G)))
    (hc' : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S))
    (he : A*B*U*F*e=B*G*H*D+B*H*(C*M-D*G-B*S))
    (hk : A*B*U*F*k= -B*H*D*S)
 :
    let h1 := A*x+B*y+C*z+D
    let h2 := E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z
    let h3 := U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)
    let f := y^2-(p*x^2+r*x+d+(q*x+s)*y)
    let g := x^3-(a*x^2+c*x+k)-(t*x^2+b*x+e)*y
    C*h2=(F*x+G*y+S)*h1-B*G*f ∧
    B*G*C*h3=B*G*(U*x*y+W*x+H*y)*h1-B*(U*x+H)*(B*G*f)+A*B*U*F*g ∧
    (h1=0 ∧ h2=0 ∧ h3=0 ↔ h1=0 ∧ f=0 ∧ g=0) := by
  intro h1 h2 h3 f g
  have e2 : C*h2=(F*x+G*y+S)*h1-B*G*f := by
    dsimp only [h2,h1,f]
    linear_combination -(x^2*hp+x*hr+hd+x*y*hq+y*hs)
  have e3 : B*G*C*h3=B*G*(U*x*y+W*x+H*y)*h1-B*(U*x+H)*(B*G*f)+A*B*U*F*g := by
    dsimp only [h1,h3,f,g]
    linear_combination -B*(U*x+H)*(x^2*hp+x*hr+hd+x*y*hq+y*hs)+x^2*ha+x*hc'+hk+x^2*y*ht+x*y*hb'+y*he
  refine ⟨e2,e3,?_⟩
  constructor
  · rintro ⟨hl,hx,hy⟩
    have hff : f=0 := by
      apply (hb.mul hg).mul_right_inj.mp
      rw [hl,hx,mul_zero,mul_zero,zero_sub] at e2
      linear_combination e2
    refine ⟨hl,hff,?_⟩
    apply (((ha1.mul hb).mul hu1).mul hf1).mul_right_inj.mp
    rw [hl,hff,hy] at e3
    linear_combination -e3
  · rintro ⟨hl,hf,hg'⟩
    refine ⟨hl,hc.mul_right_inj.mp ?_,((hb.mul hg).mul hc).mul_right_inj.mp ?_⟩
    · rw [hl,hf] at e2
      linear_combination e2
    · rw [hl,hf,hg'] at e3
      linear_combination e3



lemma quad (v : R[X]) (hv : v.natDegree ≤ 2) :
    v = C (v.coeff 0) + C (v.coeff 1)*X + C (v.coeff 2)*X^2 := by
  ext i
  by_cases hi : i ≤ 2
  · interval_cases i <;> simp [coeff_C_mul,coeff_C,coeff_X,coeff_X_pow]
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    have h2 : i ≠ 2 := by omega
    simp [coeff_eq_zero_of_natDegree_lt (show v.natDegree < i from by omega),
      coeff_C_mul,coeff_C,coeff_X,coeff_X_pow,h0,h1,h2,Ne.symm h0,Ne.symm h1,Ne.symm h2]
lemma topform (π : R[X][X] →ₐ[R] Q) (x y : Q)
    (ex : π (C X) = x) (ey : π X = y)
    (tr : Q →ₗ[R] R) (u : R)
    (t0 : tr 1=0) (t1 : tr x=0) (t2 : tr (x^2)=0) (t3 : tr y=0) (t4 : tr (x*y)=0) (t5 : tr (x^2*y)=u)
    (v w : R[X]) (hv : v.natDegree ≤ 2) (hw : w.natDegree ≤ 2) :
    tr (π (C v + C w * X)) = u * w.coeff 2 := by
  have cst (r : R) : π (C (C r)) = algebraMap R Q r := π.commutes r
  have form (a : R[X]) (ha : a.natDegree ≤ 2) :
      π (C a) = a.coeff 0 • (1:Q) + a.coeff 1 • x + a.coeff 2 • x^2 := by
    conv_lhs => rw [quad a ha]
    simp only [Algebra.smul_def,map_add,map_mul,map_pow,cst,ex,mul_one]
  rw [map_add,map_mul,form v hv,form w hw,ey]
  simp only [add_mul,smul_mul_assoc,one_mul,map_add,map_smul,smul_eq_mul,t0,t1,t2,t3,t4,t5,
    mul_zero,zero_add,add_zero]
  ring
lemma perfectTwist (tr : Q →ₗ[R] R)
    (dual : ∀ f : Q →ₗ[R] R, ∃! v : Q, ∀ h, tr (v*h)=f h)
    (Z : Q) (hu : IsUnit Z) :
    ∀ f : Q →ₗ[R] R, ∃! v : Q, ∀ h, tr (Z*(v*h))=f h := by
  intro f
  obtain ⟨v,hv,h⟩ := dual f
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  refine ⟨b*v,?_,?_⟩
  · intro x
    rw [←mul_assoc Z,←mul_assoc Z,hb,one_mul,hv]
  · intro w hw
    apply hu.mul_right_inj.mp
    rw [←mul_assoc Z b,hb,one_mul]
    exact h _ (fun x => by rw [mul_assoc]; exact hw x)

def orderedAux : Prop :=
∀ (R : Type) [CommRing R] (A B C D E F G P M S U V W H : R),
  IsUnit A → IsUnit B → IsUnit C → IsUnit D → IsUnit E → IsUnit F → IsUnit G →
  IsUnit P → IsUnit M → IsUnit S → IsUnit U →
  IsUnit (D*U-(A+B+C)*(V+W+H)) →
  IsUnit V → IsUnit W → IsUnit H → IsUnit (A+B-E) → IsUnit (A+C-F) → IsUnit (B+C-G) →
  IsUnit (A+B+C+D) → IsUnit (P+E+F-2*A) → IsUnit (M+E+G-2*B) →
  IsUnit (S+F+G-2*C) → IsUnit (U+V-E) → IsUnit (U+W-F) → IsUnit (U+H-G) →
  E+F+G+P+M+S=2*(A+B+C+D) → U+V+W+H=A+B+C+D →
  U+V+W-E-F-P+A=0 → U+V+H-E-G-M+B=0 → U+W+H-F-G-S+C=0 →
  ∀ (p q r s d t a b c e k : R),
  B*G*p= -A*F →
  B*G*q=C*E-B*F-A*G →
  A*F*t=C*E-B*F →
  B*G*r=C*P-D*F-A*S →
  B*G*s=C*M-D*G-B*S →
  B*G*d= -D*S →
  A*B*U*F*a=A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F →
  A*B*U*F*b=B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*M-D*G-B*S)+H*(C*E-B*F-A*G)) →
  A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S) →
  A*B*U*F*e=B*G*H*D+B*H*(C*M-D*G-B*S) →
  A*B*U*F*k= -B*H*D*S →
  let l := A*B*U*F
  let u := Ring.inverse (C*E) * (B*F)
  let aa : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
  let bb : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
  let gg : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
  let ll : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
  let f : Polynomial (Polynomial R) := Polynomial.X^2 - (Polynomial.C aa + Polynomial.C bb * Polynomial.X)
  let g : Polynomial (Polynomial R) := Polynomial.C gg + Polynomial.C ll * Polynomial.X
  let I := Ideal.span ({f,g} : Set (Polynomial (Polynomial R)))
  ∀ (Q : Type) [CommRing Q] [Algebra R Q] (j : ((Polynomial (Polynomial R)) ⧸ I) ≃ₐ[R] Q),
  let x : Q := j (Ideal.Quotient.mk I (Polynomial.C Polynomial.X))
  let y : Q := j (Ideal.Quotient.mk I Polynomial.X)
  let z : Q := Ring.inverse C • (-(A • x + B • y + D • (1 : Q)))
  let vdm := x*y*z*(x-y)*(x-z)*(y-z)*((x-1)*(y-1)*(z-1))
  let i1 : Fin 6 → ℕ := ![0,0,1,2,1,2]
  let i2 : Fin 6 → ℕ := ![1,2,0,0,2,1]
  let i3 : Fin 6 → ℕ := ![2,1,2,1,0,0]
  let before := fun (j i : Fin 6) (p q : Fin 6 → ℕ) (a : R) =>
    if p j < q j ∧ p i < q i then a else 0
  let K := fun j i : Fin 6 =>
    -((H+before j i i2 i1 (E-A-B)+before j i i3 i1 (F-A-C)) *
      (W+before j i i1 i2 (E-A-B)+before j i i3 i2 (G-B-C)) *
      (V+before j i i1 i3 (F-A-C)+before j i i2 i3 (G-B-C)))
  let Bp : Fin 6 → Q := ![x*(x-y)*(y-z)*(z-1),x*(x-z)*(z-y)*(y-1),y*(y-x)*(x-z)*(z-1),y*(y-z)*(z-x)*(x-1),z*(z-x)*(x-y)*(y-1),z*(z-y)*(y-x)*(x-1)]
  let Cp : Fin 6 → Q := ![x*(x-y)*(y-z),x*(x-z)*(z-y),y*(y-x)*(x-z),y*(y-z)*(z-x),z*(z-x)*(x-y),z*(z-y)*(y-x)]
  let PB := fun i => Ring.inverse (Bp i)
  let PC := fun i => Ring.inverse (Cp i)
  let RB := fun b : Fin 6 → R => ∑ i, ∑ j, (b i*K j i) • PC j
  let RC := fun c : Fin 6 → R => ∑ i, ∑ j, (K j i*c j) • PB i
  A • x+B • y+C • z+D • (1:Q)=0 ∧
  E • (x*y)+F • (x*z)+G • (y*z)+P • x+M • y+S • z=0 ∧
  U • (x*y*z)+V • (x*y)+W • (x*z)+H • (y*z)=0 ∧
  IsUnit vdm ∧ (∀ i, IsUnit (Bp i) ∧ IsUnit (Cp i)) ∧
  let ι := algebraMap R (TensorProduct R Q Q)
  let L := (Algebra.TensorProduct.includeLeft : Q →ₐ[R] TensorProduct R Q Q)
  let J := (Algebra.TensorProduct.includeRight : Q →ₐ[R] TensorProduct R Q Q)
  let D0 := ((L x)^2+L x*J x+(J x)^2-ι a*(L x+J x)-ι c-(ι t*(L x+J x)+ι b)*L y) *
    (L y+J y-ι q*J x-ι s)-(ι t*(J x)^2+ι b*J x+ι e)*(ι p*(L x+J x)+ι q*L y+ι r)
  L ((C * Ring.inverse l) • vdm) *
    (∑ i, ∑ j, K j i • TensorProduct.tmul R (PB i) (PC j)) = D0 ∧
  ∃ tr : Q →ₗ[R] R,
    tr 1=0 ∧ tr x=0 ∧ tr (x^2)=0 ∧ tr y=0 ∧ tr (x*y)=0 ∧ tr (x^2*y)=u ∧
    (∀ v w : Polynomial R, v.natDegree ≤ 2 → w.natDegree ≤ 2 →
      tr (j (Ideal.Quotient.mk I (Polynomial.C v+Polynomial.C w*Polynomial.X))) = u*w.coeff 2) ∧
    (A*E*U)*(C*Ring.inverse l)*u=1 ∧
    let ρ := fun g : Q => tr (((C * Ring.inverse l) • vdm) * g)
    let OB := fun g : Q => fun i => ρ (PB i*g)
    let OC := fun g : Q => fun j => ρ (PC j*g)
    (∀ φ : Q →ₗ[R] R, ∃! z : Q, ∀ w, ρ (z*w)=φ w) ∧
    (∀ g, RB (OB g)=g) ∧ (∀ g, RC (OC g)=g) ∧
    (∀ b, OB (RB b)=b) ∧ (∀ c, OC (RC c)=c) ∧
    (∀ b c, ρ (RB b * RC c)=∑ i, ∑ j, b i*K j i*c j) ∧
    (∀ g h b c, OB g=b → OC h=c → RB b * RC c=g*h ∧ ρ (g*h)=∑ i, ∑ j, b i*K j i*c j)

theorem orderedInner :
    Conway.Targets.sixPointCriticalFrame → LatticeAct.pointIdentity →
    Conway.Targets.sixPointResidueDuality → orderedAux := by
  intro frame cyclic residue
  unfold orderedAux
  intro R _ A B C D E F G P M S U V W H hA hB hC hD hE hF hG hP hM hS hU hsep hV hW hH hxy hxz hyz hd' hp' hq' hs' hv' hw' hh' c2 c3 cx cy cz
  intro p q r s d t a b c e k hp hq ht hr hs hd ha hb hc he hk l u aa bb gg ll f g I Q _ _ j x y z vdm i1 i2 i3 before K Bp Cp PB PC RB RC
  let π := j.toAlgHom.comp (Ideal.Quotient.mkₐ R I)
  let m := algebraMap R Q
  have hn := hB.mul hG
  have hl := ((hA.mul hB).mul hU).mul hF
  have rel' := unitCalc A B E C G F t p q hG hp hq ht
  have hu : u*(1-t*(p*t+q))=1 := by
    dsimp only [u]
    rw [mul_assoc,rel',mul_comm,Ring.mul_inverse_cancel _ (hC.mul hE)]
  have sur : Function.Surjective π := j.surjective.comp (Ideal.Quotient.mk_surjective (I:=I))
  have ex : π (Polynomial.C X) = x := rfl
  have ey : π X = y := rfl
  have cst (v : R) : π (Polynomial.C (Polynomial.C v)) = m v := π.commutes v
  have hf0 : π f = 0 := by
    change j (Ideal.Quotient.mk I f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show f ∈ I from Ideal.subset_span (by simp)), map_zero]
  have hg0 : π g = 0 := by
    change j (Ideal.Quotient.mk I g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show g ∈ I from Ideal.subset_span (by simp)), map_zero]
  have hf : y^2 - (m p*x^2+m r*x+m d+(m q*x+m s)*y)=0 := by
    simpa only [f,aa,bb,map_pow,map_sub,map_add,map_mul,cst,ex,ey] using hf0
  have hg : x^3-(m a*x^2+m c*x+m k)-(m t*x^2+m b*x+m e)*y=0 := by
    simpa only [g,gg,ll,map_pow,map_sub,map_add,map_mul,map_neg,neg_mul,←sub_eq_add_neg,cst,ex,ey] using hg0
  have e1 : A • x + B • y + C • z + D • (1:Q) = 0 := by
    dsimp only [z]
    rw [smul_smul,Ring.mul_inverse_cancel _ hC,one_smul]
    abel
  obtain ⟨e2,e3,hw,hvd⟩ := polycollect x y z A B C D E F G P M S U V W H p q r s d t a b c e k
    hC hB hG hp hq hr hs hd ht ha hb hc he hk hD hP hM hS hV hW hH hxy hxz hyz hsep hd' hp' hq' hs' hv' hw' hh' c2 c3 cx cy cz e1 hf hg
  have hv : IsUnit (del x y z * fin x y z) := by
    refine (show x*y*z*((x-1)*(y-1)*(z-1))*(x-y)*(x-z)*(y-z) = del x y z * fin x y z from ?_) ▸ hvd
    unfold del fin
    ring
  have av : V = E+P+M-(A+B+D) := by linear_combination c3-cz-c2
  have aw : W = F+P+S-(A+C+D) := by linear_combination c3-cy-c2
  have ah : H = G+M+S-(B+C+D) := by linear_combination c3-cx-c2
  have au : U = E+F+G-(A+B+C) := by linear_combination cx+cy+cz-2*c3+c2
  have co := geo cyclic x y z A B C D E F G P M S U V W H p q r s d t a b c e k
    c2 au av aw ah (hn.mul hC) hl hp hq hr hs hd ht ha hb hc he hk e1 e2 e3 hv
  obtain ⟨vb,vc⟩ := denUnits x y z hv
  refine ⟨e1,e2,e3,hv,fun i => ⟨vb i,vc i⟩,?_⟩
  intro ι L J D0
  refine ⟨co,?_⟩
  unfold Conway.Targets.sixPointCriticalFrame at frame
  obtain ⟨coords,hsur⟩ := coord f g (frame R p q r s d t a b c e k u hu) j
  unfold Conway.Targets.sixPointResidueDuality at residue
  obtain ⟨tr,t0,t1,t2,t3,t4,t5,_,inv,rr,_⟩ := residue R p q r s d t a b c e k u hu Q j

  have dual : ∀ φ : Q →ₗ[R] R, ∃! v : Q, ∀ h, tr (v*h)=φ h := by
    intro φ
    refine ⟨_,rr φ,?_⟩
    intro b' hb'
    have ee : tr.comp (LinearMap.mul R Q b') = φ := LinearMap.ext hb'
    exact (inv b').symm.trans (by rw [ee])
  have unit : IsUnit ((C*Ring.inverse l) • vdm) := by
    rw [Algebra.smul_def]
    have ud : IsUnit (Ring.inverse l) := isUnit_of_mul_isUnit_right
      (show IsUnit (l * Ring.inverse l) by rw [Ring.mul_inverse_cancel _ hl]; exact isUnit_one)
    exact ((hC.mul ud).map (algebraMap R Q)).mul hv
  have norm : (A*E*U)*(C*Ring.inverse l)*u=1 := by
    calc
      _ = (l * Ring.inverse l) * (C*E * Ring.inverse (C*E)) := by dsimp only [l,u]; ring
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hl, Ring.mul_inverse_cancel _ (hC.mul hE),one_mul]
  refine ⟨tr,t0,t1,t2,t3,t4,t5,topform π x y ex ey tr u t0 t1 t2 t3 t4 t5,norm,?_⟩
  intro ρ OB OC
  refine ⟨perfectTwist tr dual _ unit,?_⟩
  exact LatticeAct.use coords hsur PB PC K tr D0 ((C * Ring.inverse l) • vdm) co inv

lemma signedRows (x y z A B C D E F G P M : Q) :
  let S := 2*(A+B+C+D)-E-F-G-P-M
  let U := E+F+G-A-B-C
  let V := E+P+M-A-B-D
  let W := F+P+S-A-C-D
  let H := G+M+S-B-C-D
    let h1 := A*x+B*y+C*z+D
    let h2 := E*(x*y)+F*(x*z)+G*(y*z)+P*x+M*y+S*z
    let h3 := U*(x*y*z)+V*(x*y)+W*(x*z)+H*(y*z)
    let dx := -(H*(x-1)*(x-y)*(x-z)+(E-A-B)*x*(x-1)*(x-z)+(F-A-C)*x*(x-1)*(x-y)+(P-A-D)*x*(x-y)*(x-z))
    let dy := -(W*(y-1)*(y-x)*(y-z)+(E-A-B)*y*(y-1)*(y-z)+(G-B-C)*y*(y-1)*(y-x)+(M-B-D)*y*(y-x)*(y-z))
    let dz := -(V*(z-1)*(z-x)*(z-y)+(F-A-C)*z*(z-1)*(z-y)+(G-B-C)*z*(z-1)*(z-x)+(S-C-D)*z*(z-x)*(z-y))
    let v := x*y*z*((x-1)*(y-1)*(z-1))*(x-y)*(x-z)*(y-z)
    (dx=x^2*h1-x*h2+h3 ∧ dy=y^2*h1-y*h2+h3 ∧ dz=z^2*h1-z*h2+h3 ∧
      Matrix.det !![x^2,-x,1; y^2,-y,1; z^2,-z,1] * v =
        (x*(x-1)*(x-y)*(x-z))*(y*(y-1)*(y-x)*(y-z))*(z*(z-1)*(z-x)*(z-y)) ∧
      (IsUnit v → (dx=0 ∧ dy=0 ∧ dz=0 ↔ h1=0 ∧ h2=0 ∧ h3=0))) := by
  intro S U V W H h1 h2 h3 dx dy dz v
  have ex : dx=x^2*h1-x*h2+h3 := by dsimp only [dx,h1,h2,h3,H,W,V,U,S]; ring
  have ey : dy=y^2*h1-y*h2+h3 := by dsimp only [dy,h1,h2,h3,H,W,V,U,S]; ring
  have ez : dz=z^2*h1-z*h2+h3 := by dsimp only [dz,h1,h2,h3,H,W,V,U,S]; ring
  refine ⟨ex,ey,ez,?_,?_⟩
  · let mat : Matrix (Fin 3) (Fin 3) Q := !![x^2,-x,1; y^2,-y,1; z^2,-z,1]
    change mat.det * v = _
    simp only [Matrix.det_fin_three, v,
      show mat 0 0 = x^2 from rfl,
      show mat 0 1 = -x from rfl,
      show mat 0 2 = 1 from rfl,
      show mat 1 0 = y^2 from rfl,
      show mat 1 1 = -y from rfl,
      show mat 1 2 = 1 from rfl,
      show mat 2 0 = z^2 from rfl,
      show mat 2 1 = -z from rfl,
      show mat 2 2 = 1 from rfl]
    ring
  · intro hv
    have yz := isUnit_of_mul_isUnit_right hv
    have xz := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hv)
    have xy := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hv))
    rw [ex,ey,ez]
    constructor
    · rintro ⟨a,b,c⟩
      have d : (x+y)*h1-h2=0 := by
        apply xy.mul_right_inj.mp
        linear_combination a-b
      have e : (x+z)*h1-h2=0 := by
        apply xz.mul_right_inj.mp
        linear_combination a-c
      have i : h1=0 := by
        apply yz.mul_right_inj.mp
        linear_combination d-e
      have j : h2=0 := by linear_combination (x+y)*i-d
      exact ⟨i,j,by linear_combination a-x^2*i+x*j⟩
    · rintro ⟨i,j,k⟩
      simp only [i,j,k,mul_zero,sub_self,add_zero,and_self]

end SixRead
open SixRead

set_option maxHeartbeats 800000 in
lemma actualFromPoint :
    Conway.Targets.sixPointCriticalFrame → LatticeAct.pointIdentity →
    Conway.Targets.sixPointResidueDuality → Conway.Targets.sixPointCyclicCoevaluation := by
  intro frame cyclic residue
  unfold Conway.Targets.sixPointCyclicCoevaluation
  intro R _ A B C D E F G P M S U V W H hA hB hC hD hE hF hG hP hM hS hU hsep hV hW hH hxy hxz hyz hd' hp' hq' hs' hv' hw' hh'
  intro n l p q r s d t a b c e k u
  have c2 : E+F+G+P+M+S=2*(A+B+C+D) := by dsimp only [S]; ring
  have c3 : U+V+W+H=A+B+C+D := by dsimp only [U,V,W,H,S]; ring
  have cx : U+V+W-E-F-P+A=0 := by dsimp only [U,V,W,S]; ring
  have cy : U+V+H-E-G-M+B=0 := by dsimp only [U,V,H,S]; ring
  have cz : U+W+H-F-G-S+C=0 := by dsimp only [U,W,H,S]; ring
  have hn := hB.mul hG
  have hl := ((hA.mul hB).mul hU).mul hF

  have hp : B*G*p= -A*F := Ring.mul_inverse_cancel_left _ _ hn
  have hq : B*G*q=C*E-B*F-A*G := Ring.mul_inverse_cancel_left _ _ hn
  have ht : A*F*t=C*E-B*F := Ring.mul_inverse_cancel_left _ _ (hA.mul hF)
  have hr : B*G*r=C*P-D*F-A*S := Ring.mul_inverse_cancel_left _ _ hn
  have hs : B*G*s=C*M-D*G-B*S := Ring.mul_inverse_cancel_left _ _ hn
  have hd : B*G*d= -D*S := Ring.mul_inverse_cancel_left _ _ hn
  have ha : A*B*U*F*a=A*B*G*W+B*U*(C*P-D*F-A*S)-B*H*A*F := Ring.mul_inverse_cancel_left _ _ hl
  have hb : A*B*U*F*b=B*G*(B*W+U*D+H*A-C*V)+B*(U*(C*M-D*G-B*S)+H*(C*E-B*F-A*G)) := Ring.mul_inverse_cancel_left _ _ hl
  have hc : A*B*U*F*c=B*G*W*D-B*U*D*S+B*H*(C*P-D*F-A*S) := Ring.mul_inverse_cancel_left _ _ hl
  have he : A*B*U*F*e=B*G*H*D+B*H*(C*M-D*G-B*S) := Ring.mul_inverse_cancel_left _ _ hl
  have hk : A*B*U*F*k= -B*H*D*S := Ring.mul_inverse_cancel_left _ _ hl
  have ht' : A*B*U*F*t=B*G*U*A+B*U*(C*E-B*F-A*G) := by linear_combination B*U*ht
  have rel' := unitCalc A B E C G F t p q hG hp hq ht
  refine ⟨?_,?_,?_⟩
  · intro T _ m x y z
    intro h1 h2 h3 f g dx dy dz v
    refine ⟨?_,?_⟩
    · simpa only [dx,dy,dz,v,h1,h2,h3,H,W,V,U,S,map_sub,map_add,map_mul,map_ofNat] using
        (signedRows x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G) (m P) (m M))
    refine ⟨?_,?_⟩
    · rintro ⟨ex,ey,ez⟩
      have hv' := weightUnit x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G)
        (m P) (m M) (m S) (m U) (m V) (m W) (m H)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hd'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hp'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hq'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hs'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hv'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hw'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hh'.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c2)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c3)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cx)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cy)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cz)
        ex ey ez
      exact allFactors x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G)
        (m P) (m M) (m S) (m U) (m V) (m W) (m H)
        (hD.map m) (hP.map m) (hM.map m) (hS.map m) (hV.map m) (hW.map m) (hH.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hxy.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hxz.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hyz.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat] using hsep.map m)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c2)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m c3)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cx)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cy)
        (by simpa only [map_sub,map_add,map_mul,map_ofNat,map_zero] using congrArg m cz)
        ex ey ez hv'
    exact SixRead.eqns x y z (m A) (m B) (m C) (m D) (m E) (m F) (m G) (m P) (m M)
      (m S) (m U) (m V) (m W) (m H) (m p) (m q) (m r) (m s) (m d) (m t) (m a) (m b) (m c) (m e) (m k)
      (hA.map m) (hF.map m) (hU.map m) (hC.map m) (hB.map m) (hG.map m)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hp)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hq)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hr)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hs)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hd)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m ht')
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m ha)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hb)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hc)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m he)
      (by simpa only [map_sub,map_add,map_mul,map_neg] using congrArg m hk)

  · dsimp only [u]
    rw [mul_assoc,rel',mul_comm,Ring.mul_inverse_cancel _ (hC.mul hE)]
  · have inner := orderedInner frame cyclic residue
    unfold orderedAux at inner
    exact inner R A B C D E F G P M S U V W H hA hB hC hD hE hF hG hP hM hS hU hsep hV hW hH hxy hxz hyz
      hd' hp' hq' hs' hv' hw' hh' c2 c3 cx cy cz p q r s d t a b c e k hp hq ht hr hs hd ha hb hc he hk



theorem Conway.Proofs.sixPointCyclicCoevaluation :
    Conway.Targets.sixPointCriticalFrame → Conway.Targets.sixPointResidueDuality →
    Conway.Targets.sixPointGradientBezout → Conway.Targets.sixPointCyclicCoevaluation := by
  intro frame res gr
  exact actualFromPoint frame (pointWithPaths gr) res
