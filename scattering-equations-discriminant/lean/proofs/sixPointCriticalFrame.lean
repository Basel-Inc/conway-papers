import ConwayLane.DoubleCopy.Lemmas

open Polynomial

private theorem axiomSixPairDivision :
∀ (R : Type) [CommRing R] (p q r s d t a b c e k u : R),
  u * (1 - t * (p*t + q)) = 1 →
  let A : Polynomial R := Polynomial.C p * Polynomial.X^2 + Polynomial.C r * Polynomial.X + Polynomial.C d
  let B : Polynomial R := Polynomial.C q * Polynomial.X + Polynomial.C s
  let G : Polynomial R := Polynomial.X^3 - (Polynomial.C a * Polynomial.X^2 + Polynomial.C c * Polynomial.X + Polynomial.C k)
  let L : Polynomial R := -(Polynomial.C t * Polynomial.X^2 + Polynomial.C b * Polynomial.X + Polynomial.C e)
  ∀ f g : Polynomial R, ∃! z : Polynomial R × Polynomial R,
    z.1.natDegree ≤ 2 ∧ z.2.natDegree ≤ 2 ∧
    ∃ v w : Polynomial R,
      f = z.1 + G*v + A*L*w ∧ g = z.2 + L*v + (G+B*L)*w := by
  intro R _ p q r s d t a b c e k u hu A B G L f g
  let P : Polynomial R := -(C a * X^2 + C c * X + C k)
  let H := C (p*t) * X + C (p*b + r*t + p*t*a)
  let M := C u * (A*L + H*G)
  let Q := C u * (G+B*L + H*L) - X^3
  have hP : P.natDegree ≤ 2 := by
    unfold P
    compute_degree
  have hL : L.natDegree ≤ 2 := by
    unfold L
    compute_degree
  have vanish (z w : Polynomial R) (eq : z = w) (hw : w.natDegree ≤ 2) :
      z.natDegree ≤ 2 := eq.symm ▸ hw
  have hM : M.natDegree ≤ 2 := by
    let h := p*b + r*t + p*t*a
    apply vanish M (C u * (C (-(p*e+r*b+d*t+p*t*c+h*a))*X^2 +
        C (-(r*e+d*b+p*t*k+h*c))*X + C (-(d*e+h*k))))
    · unfold M A L H G h
      simp only [map_add,map_neg,map_mul]
      ring
    · compute_degree
  have hQ : Q.natDegree ≤ 2 := by
    let h := p*b + r*t + p*t*a
    apply vanish Q (C u * (C (-(a+q*b+s*t+p*t*b+h*t))*X^2 +
        C (-(c+q*e+s*b+p*t*e+h*b))*X + C (-(k+s*e+h*e))))
    · have unit := congrArg (C : R →+* Polynomial R) hu
      unfold Q B L H G h
      simp only [map_add,map_sub,map_one,map_neg,map_mul] at unit ⊢
      linear_combination X^3 * unit
    · compute_degree
  have orig (z : Polynomial R × Polynomial R) :
      (∃ v w, f = z.1 + G*v + A*L*w ∧ g = z.2 + L*v + (G+B*L)*w) ↔
      (∃ v w, f = z.1 + (X^3+P)*v + M*w ∧ g = z.2 + (X^3+Q)*w + L*v) := by
    have eq : G = X^3+P := by dsimp only [G,P]; ring
    have unit := congrArg (C : R →+* Polynomial R) hu
    rw [map_mul,map_one] at unit
    constructor
    · rintro ⟨v,w,rfl,rfl⟩
      refine ⟨v-H*w,C (1-t*(p*t+q))*w,?_,?_⟩
      · unfold M
        rw [← eq]
        linear_combination -(A*L+H*G)*w * unit
      · unfold Q
        linear_combination -(G+B*L+H*L)*w * unit
    · rintro ⟨v,w,rfl,rfl⟩
      refine ⟨v+C u*H*w,C u*w,?_,?_⟩
      · unfold M
        rw [← eq]
        ring
      · unfold Q
        ring
  have low {U V v w : Polynomial R} {n : ℕ} (hU : U.natDegree ≤ 2)
      (hV : V.natDegree ≤ 2) (hv : v.natDegree ≤ n) (hw : w.natDegree ≤ n) :
      (U*v+V*w).natDegree ≤ n+2 := by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  have top {U V v w : Polynomial R} {n : ℕ} (hU : U.natDegree ≤ 2)
      (hV : V.natDegree ≤ 2) (hv : v.natDegree ≤ n) (hw : w.natDegree ≤ n) :
      ((X^3+U)*v+V*w).coeff (n+3) = v.coeff n := by
    rw [add_mul,add_assoc,coeff_add,coeff_X_pow_mul,
        coeff_eq_zero_of_natDegree_lt (show (U*v+V*w).natDegree < n+3 from
          Nat.lt_succ_of_le (low hU hV hv hw)),add_zero]
  have step (n : ℕ) {U V x y : Polynomial R} (hU : U.natDegree ≤ 2)
      (hV : V.natDegree ≤ 2) (hx : x.natDegree ≤ n+3) :
      (x - ((X^3+U)*monomial n (x.coeff (n+3)) + V*monomial n (y.coeff (n+3)))).natDegree ≤ n+2 := by
    let v := monomial n (x.coeff (n+3))
    let w := monomial n (y.coeff (n+3))
    have hv : v.natDegree ≤ n := natDegree_monomial_le _
    have hw : w.natDegree ≤ n := natDegree_monomial_le _
    have bd : ((X^3+U)*v+V*w).natDegree ≤ n+3 := by
      rw [add_mul,add_assoc]
      exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_comm n 3 ▸ Nat.add_le_add (natDegree_X_pow_le 3) hv))
        ((low hU hV hv hw).trans (by omega)))
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i hi
    rw [coeff_sub]
    by_cases h : i = n+3
    · rw [h, top hU hV hv hw]
      simp [v]
    rw [coeff_eq_zero_of_natDegree_lt (hx.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (bd.trans_lt (by omega)), sub_zero]
  have div (n : ℕ) (x y : Polynomial R) (hx : x.natDegree ≤ n+2) (hy : y.natDegree ≤ n+2) :
      ∃ i j v w : Polynomial R, i.natDegree ≤ 2 ∧ j.natDegree ≤ 2 ∧
        x = i + (X^3+P)*v + M*w ∧ y = j + (X^3+Q)*w + L*v := by
    induction n generalizing x y with
    | zero => exact ⟨x,y,0,0,hx,hy,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨i,j,v,w,hi,hj,ex,ey⟩ := ih _ _
        (step n (y := y) hP hM hx) (step n (y := x) hQ hL hy)
      exact ⟨i,j,v+monomial n (x.coeff (n+3)),w+monomial n (y.coeff (n+3)),
        hi,hj,by linear_combination ex,by linear_combination ey⟩
  have unique {v w : Polynomial R}
      (hv : ((X^3+P)*v+M*w).natDegree ≤ 2)
      (hw : ((X^3+Q)*w+L*v).natDegree ≤ 2) : v = 0 ∧ w = 0 := by
    have drop {U V x y : Polynomial R} (hU : U.natDegree ≤ 2) (hV : V.natDegree ≤ 2)
        (hx : ((X^3+U)*x+V*y).natDegree ≤ 2) (hxy : y.natDegree ≤ x.natDegree) : x = 0 := by
      have c := top hU hV le_rfl hxy
      rw [coeff_eq_zero_of_natDegree_lt (hx.trans_lt (by omega)), coeff_natDegree] at c
      exact leadingCoeff_eq_zero.mp c.symm
    rcases le_total v.natDegree w.natDegree with le|le
    · have zw := drop hQ hL hw le
      exact ⟨drop hP hM hv (by simp [zw]),zw⟩
    · have zv := drop hP hM hv le
      exact ⟨zv,drop hQ hL hw (by simp [zv])⟩
  obtain ⟨i,j,v,w,hi,hj,ef,eg⟩ := div (max f.natDegree g.natDegree) f g (by omega) (by omega)
  refine ⟨(i,j),⟨hi,hj,(orig _).mpr ⟨v,w,ef,eg⟩⟩,?_⟩
  rintro ⟨i',j'⟩ ⟨hi',hj',hz⟩
  obtain ⟨v',w',ef',eg'⟩ := (orig _).mp hz
  simp only at hi' hj' ef' eg'
  have ei : (X^3+P)*(v-v')+M*(w-w') = i'-i := by linear_combination ef'-ef
  have ej : (X^3+Q)*(w-w')+L*(v-v') = j'-j := by linear_combination eg'-eg
  obtain ⟨ev,ew⟩ := unique (v := v-v') (w := w-w')
    (ei.symm ▸ (natDegree_sub_le i' i).trans (max_le hi' hi))
    (ej.symm ▸ (natDegree_sub_le j' j).trans (max_le hj' hj))
  rw [ev,ew,mul_zero,mul_zero,add_zero] at ei ej
  exact Prod.ext (sub_eq_zero.mp ei.symm) (sub_eq_zero.mp ej.symm)

theorem Conway.Proofs.sixPointCriticalFrame : Conway.Targets.sixPointCriticalFrame := by
  intro R _ p q r s d t a b c e k u hu A B G L F J h
  let pair := fun (v w : Polynomial R) => C v + C w * X
  have pairDiv (z : Polynomial (Polynomial R)) :
      ∃ v w m, z = pair v w + F*m := by
    induction z using Polynomial.induction_on with
    | C v => exact ⟨v,0,0,by simp [pair]⟩
    | add z z' hz hz' =>
      obtain ⟨v,w,m,eq⟩ := hz
      obtain ⟨v',w',m',eq'⟩ := hz'
      refine ⟨v+v',w+w',m+m',?_⟩
      rw [eq,eq']
      simp only [pair,map_add]
      ring
    | monomial i x ih =>
      obtain ⟨v,w,m,eq⟩ := ih
      refine ⟨A*w,v+B*w,m*X+C w,?_⟩
      rw [pow_succ,← mul_assoc,eq]
      simp only [pair,F,map_mul,map_add]
      ring
  have pairUnique {v w v' w' : Polynomial R} {m m' : Polynomial (Polynomial R)}
      (eq : pair v w + F*m = pair v' w' + F*m') : v = v' ∧ w = w' := by
    have drop : (X^(2:ℕ))*(m-m') = pair v' w' - pair v w + pair A B*(m-m') := by
      change pair v w + (X^2-pair A B)*m = pair v' w' + (X^2-pair A B)*m' at eq
      linear_combination eq
    have dp (i j : Polynomial R) : (pair i j).natDegree ≤ 1 := by
      unfold pair
      compute_degree
    have bd : (pair v' w' - pair v w + pair A B*(m-m')).natDegree < (m-m').natDegree + 2 := by
      have h1 := (natDegree_sub_le _ _).trans (max_le (dp v' w') (dp v w))
      have h2 := natDegree_mul_le.trans (Nat.add_le_add (dp A B) (le_refl (m-m').natDegree))
      exact (natDegree_add_le _ _).trans_lt (max_lt (h1.trans_lt (by omega)) (h2.trans_lt (by omega)))
    have z := coeff_eq_zero_of_natDegree_lt bd
    rw [← drop,coeff_X_pow_mul,coeff_natDegree] at z
    have eqm := sub_eq_zero.mp (leadingCoeff_eq_zero.mp z)
    rw [eqm] at eq
    have same := add_right_cancel eq
    constructor
    · simpa [pair] using congrArg (fun l : Polynomial (Polynomial R) => l.coeff 0) same
    · simpa [pair] using congrArg (fun l : Polynomial (Polynomial R) => l.coeff 1) same
  obtain ⟨f,g,m,dec⟩ := pairDiv h
  have prod (i j v w : Polynomial R) : pair i j + J*pair v w =
      pair (i+G*v+A*L*w) (j+L*v+(G+B*L)*w) + F*(C L * C w) := by
    simp only [J,pair,F,map_mul,map_add]
    ring
  have lift (z : Polynomial R × Polynomial R) :
      (∃ v w, f = z.1 + G*v + A*L*w ∧ g = z.2 + L*v + (G+B*L)*w) ↔
      (∃ m n, h = pair z.1 z.2 + F*m + J*n) := by
    constructor
    · rintro ⟨v,w,ev,ew⟩
      refine ⟨m-C L*C w,pair v w,?_⟩
      rw [dec,ev,ew]
      linear_combination -(prod z.1 z.2 v w)
    · rintro ⟨i,j,e0⟩
      obtain ⟨v,w,n,en⟩ := pairDiv j
      refine ⟨v,w,?_⟩
      apply pairUnique (m := m) (m' := C L*C w+i+J*n)
      rw [← dec,e0,en]
      linear_combination prod z.1 z.2 v w
  obtain ⟨z,⟨hi,hj,hz⟩,uniq⟩ := axiomSixPairDivision R p q r s d t a b c e k u hu f g
  refine ⟨z,⟨hi,hj,(lift z).mp hz⟩,?_⟩
  rintro z' ⟨hi',hj',hz'⟩
  exact uniq z' ⟨hi',hj',(lift z').mpr hz'⟩

