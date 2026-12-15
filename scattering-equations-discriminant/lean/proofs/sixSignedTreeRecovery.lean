import ConwayLane.DoubleCopy.Lemmas

set_option maxHeartbeats 3800000 in
private theorem reduceRoots :
    Conway.Targets.sixSquareCalibration → (∀ (R : Type) [CommRing R],
  let chart := fun (p : Fin 15 → R) (s : Fin 11 → Rˣ) =>
    p 0 + p 1 + p 2 + p 3 + p 4 = 0 ∧
    p 0 + p 5 + p 6 + p 7 + p 8 = 0 ∧
    p 1 + p 5 + p 9 + p 10 + p 11 = 0 ∧
    p 2 + p 6 + p 9 + p 12 + p 13 = 0 ∧
    p 3 + p 7 + p 10 + p 12 + p 14 = 0 ∧
    p 4 + p 8 + p 11 + p 13 + p 14 = 0 ∧
    p 0 + p 1 + p 2 + p 3 + p 4 + p 5 + p 6 + p 7 + p 8 + p 9 + p 10 + p 11 + p 12 + p 13 + p 14 = 0 ∧
    (s 0 : R) = p 1 ∧
    (s 1 : R) = p 1 + p 3 + p 10 ∧
    (s 2 : R) = p 13 ∧
    (s 3 : R) = p 8 ∧
    (s 4 : R) = p 10 ∧
    (s 5 : R) = p 7 ∧
    (s 6 : R) = p 1 + p 4 + p 11 ∧
    (s 7 : R) = p 4 ∧
    (s 8 : R) = p 12 ∧
    (s 9 : R) = p 0 + p 4 + p 8 ∧
    (s 10 : R) = p 6
  let reads := fun (s : Fin 11 → Rˣ) (m : Fin 12 → R) =>
    let v := fun i => (↑((s i)⁻¹) : R)
    let T := fun i j k => v i * v j * v k
    m 0 = T 0 1 2 ∧ m 1 = T 0 1 3 ∧
    -m 2 = m 0 + T 1 4 2 ∧ m 3 = m 0 + T 0 5 2 ∧
    m 4 = T 0 6 5 ∧ -m 5 = m 4 + T 6 7 5 ∧
    -m 6 = m 7 + m 1 + T 1 3 4 + T 9 3 4 ∧
    m 7 = T 0 3 8 + T 9 3 8 ∧
    m 8 = -m 9 - m 10 - m 6 - m 7 + T 9 7 4 ∧
    -m 9 = m 7 + T 0 6 8 + T 6 7 8 + T 9 7 8 ∧
    -m 10 = T 10 4 1 + T 10 6 0 + T 10 4 7 + T 10 6 7 + T 10 1 0 ∧
    m 11 = T 10 1 0 + T 10 6 0
  ∀ (p q : Fin 15 → R) (s t : Fin 11 → Rˣ) (m : Fin 12 → R),
    chart p s → chart q t → reads s m →
    (reads t m ↔ ∃ ζ : Rˣ, ζ ^ 3 = 1 ∧ ∀ i, q i = (ζ : R) * p i)) := by
  intro solve
  intro R _ chart reads p q s t m ps qt sm
  let compatible := fun (s : Fin 11 → Rˣ) =>
    (s 10 : R) = (s 1 : R) - s 2 - s 3 ∧
    (s 8 : R) = (s 2 : R) + s 3 + s 6 - s 1 - s 5
  have check (a : Fin 15 → R) (z : Fin 11 → Rˣ) (data : chart a z) : compatible z := by
    rcases data with ⟨ar0,ar1,ar2,ar3,ar4,ar5,ar6,am0,am1,am2,am3,am4,am5,am6,am7,am8,am9,am10⟩
    constructor
    · rw [am10,am1,am2,am3]
      linear_combination ar1 + ar3 + ar5 - ar6
    · rw [am8,am2,am3,am6,am1,am5]
      linear_combination ar1 + ar3 + ar4 - ar6 - (ar1+ar3+ar5-ar6)
  have hs := check p s ps
  have ht := check q t qt
  let r : R := ↑(s 0 * s 1 * s 2)
  let fit := fun (P w a b c d u v ρ : R) =>
    a * (r*m 1) = 1 ∧ u * (r*(-m 2) - 1) = 1 ∧ b * (r*m 3 - 1) = 1 ∧
    c * (b * (r*m 4)) = 1 ∧ v * (b*c*(r*(-m 5)) - 1) = 1 ∧
    d * (a*u*(r*(-m 6)-r*m 7-(r*m 1)*(r*(-m 2)))) = 1 ∧
    w = u*d*v*(r*m 8-r*(-m 9)-r*(-m 10)-r*(-m 6)+r*m 7) ∧
    c*(r*m 11)*(P-(1+a)*w) = P+c*w ∧
    a*d*(r*m 7)*((1+a+c)*w-(1+b)*P) = 1+d*P ∧ ρ = m 0*P*w
  have assembly (z : Fin 11 → Rˣ) (hz : compatible z)
      (hm : reads z m) (hr : r = (↑(z 0 * z 1 * z 2) : R)) :
      fit (((z 1) : R) * ↑((z 0)⁻¹)) (((z 2) : R) * ↑((z 0)⁻¹)) (((z 3) : R) * ↑((z 2)⁻¹)) (((z 5) : R) * ↑((z 1)⁻¹)) (((z 6) : R) * ↑((z 2)⁻¹)) (((z 9) : R) * ↑((z 1)⁻¹)) (((z 4) : R) * ↑((z 0)⁻¹)) (((z 7) : R) * ↑((z 0)⁻¹)) ((↑((z 0)⁻¹) : R)^3) := by
    let x := fun (i : Fin 11) => (↑(z i) : R)
    let y := fun (i : Fin 11) => (↑((z i)⁻¹) : R)
    have xy (i : Fin 11) : x i * y i = 1 := Units.mul_inv (z i)
    have hr' : r = x 0 * x 1 * x 2 := by simpa only [x, Units.val_mul] using hr
    have j13 : x 10 = x 1 - x 2 - x 3 := hz.1
    have j34 : x 8 = x 2 + x 3 + x 6 - x 1 - x 5 := hz.2
    change fit (x 1 * y 0) (x 2 * y 0) (x 3 * y 2) (x 5 * y 1) (x 6 * y 2) (x 9 * y 1) (x 4 * y 0) (x 7 * y 0) (y 0 ^ 3)
    rcases hm with ⟨m0,m1,m2,m3,m4,m5,m6,m7,m8,_,_,m11⟩
    change m 0 = y 0 * y 1 * y 2 at m0
    change m 1 = y 0 * y 1 * y 3 at m1
    change -m 2 = m 0 + y 1 * y 4 * y 2 at m2
    change m 3 = m 0 + y 0 * y 5 * y 2 at m3
    change m 4 = y 0 * y 6 * y 5 at m4
    change -m 5 = m 4 + y 6 * y 7 * y 5 at m5
    change -m 6 = m 7 + m 1 + y 1 * y 3 * y 4 + y 9 * y 3 * y 4 at m6
    change m 7 = y 0 * y 3 * y 8 + y 9 * y 3 * y 8 at m7
    change m 8 = -m 9 - m 10 - m 6 - m 7 + y 9 * y 7 * y 4 at m8
    change m 11 = y 10 * y 1 * y 0 + y 10 * y 6 * y 0 at m11
    have u24 : r*m 1 = x 2*y 3 := by
      rw [hr',m1]
      calc
        _ = (x 0 * y 0) * (x 1 * y 1) * x 2 * y 3 := by ring
        _ = _ := by simp only [xy] <;> ring
    have u03 : r*(-m 2) = 1+x 0*y 4 := by
      rw [hr',m2,m0]
      calc
        _ = (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) + x 0 * (x 1 * y 1) * (x 2 * y 2) * y 4 := by ring
        _ = _ := by simp only [xy] <;> ring
    have u23 : r*m 3 = 1+x 1*y 5 := by
      rw [hr',m3,m0]
      calc
        _ = (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) + (x 0 * y 0) * x 1 * (x 2 * y 2) * y 5 := by ring
        _ = _ := by simp only [xy] <;> ring
    have u15 : r*m 4 = x 1*x 2*y 6*y 5 := by
      rw [hr',m4]
      calc
        _ = (x 0 * y 0) * x 1 * x 2 * y 5 * y 6 := by ring
        _ = _ := by simp only [xy] <;> ring
    have u13 : r*(-m 5) = x 1*x 2*y 6*y 5*(1+x 0*y 7) := by
      rw [hr',m5,m4]
      calc
        _ = (x 0 * y 0) * x 1 * x 2 * y 5 * y 6 + x 0 * x 1 * x 2 * y 5 * y 6 * y 7 := by ring
        _ = _ := by simp only [xy] <;> ring
    have u04 : r*(-m 6)-r*m 7-(r*m 1)*(r*(-m 2)) = x 0*x 1*x 2*y 9*y 3*y 4 := by
      rw [u24,u03,m6,m1,hr']
      calc
        _ = - x 2 * y 3 - x 0 * x 2 * y 3 * y 4 + (x 0 * y 0) * (x 1 * y 1) * x 2 * y 3 + x 0 * (x 1 * y 1) * x 2 * y 3 * y 4 + x 0 * x 1 * x 2 * y 3 * y 4 * y 9 := by ring
        _ = _ := by simp only [xy] <;> ring
    have u44 : r*m 8-r*(-m 9)-r*(-m 10)-r*(-m 6)+r*m 7 = x 0*x 1*x 2*y 9*y 7*y 4 := by
      rw [m8,hr']
      ring
    have p13 : x 1*y 0-(1+x 3*y 2)*(x 2*y 0) = x 10*y 0 := by
      rw [j13]
      calc
        _ = y 0 * x 1 - y 0 * x 2 - y 0 * (x 2 * y 2) * x 3 := by ring
        _ = _ := by simp only [xy] <;> ring
    have p34 : (1+x 3*y 2+x 6*y 2)*(x 2*y 0)-(1+x 5*y 1)*(x 1*y 0) = x 8*y 0 := by
      rw [j34]
      calc
        _ = y 0 * x 2 - y 0 * x 1 + y 0 * (x 2 * y 2) * x 3 + y 0 * (x 2 * y 2) * x 6 - y 0 * (x 1 * y 1) * x 5 := by ring
        _ = _ := by simp only [xy] <;> ring
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [u24]
      calc
        _ = (x 2 * y 2) * (x 3 * y 3) := by ring
        _ = _ := by simp only [xy] <;> ring
    · rw [u03]
      calc
        _ = (x 0 * y 0) * (x 4 * y 4) := by ring
        _ = _ := by simp only [xy] <;> ring
    · rw [u23]
      calc
        _ = (x 1 * y 1) * (x 5 * y 5) := by ring
        _ = _ := by simp only [xy] <;> ring
    · rw [u15]
      calc
        _ = (x 1 * y 1) * (x 2 * y 2) * (x 5 * y 5) * (x 6 * y 6) := by ring
        _ = _ := by simp only [xy] <;> ring
    · rw [u13]
      calc
        _ = - y 0 * x 7 + y 0 * (x 1 * y 1) * (x 2 * y 2) * (x 5 * y 5) * (x 6 * y 6) * x 7 + (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) * (x 5 * y 5) * (x 6 * y 6) * (x 7 * y 7) := by ring
        _ = _ := by simp only [xy] <;> ring
    · rw [u04]
      calc
        _ = (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) * (x 3 * y 3) * (x 4 * y 4) * (x 9 * y 9) := by ring
        _ = _ := by simp only [xy] <;> ring
    · symm
      rw [u44]
      calc
        _ = (x 0 * y 0) * y 0 * (x 1 * y 1) * x 2 * (x 4 * y 4) * (x 7 * y 7) * (x 9 * y 9) := by ring
        _ = _ := by simp only [xy] <;> ring
    · rw [p13,m11,hr']
      calc
        _ = (x 0 * y 0) * y 0 * (x 1 * y 1) * (x 2 * y 2) * x 6 * (x 10 * y 10) + (x 0 * y 0) * y 0 * x 1 * (x 2 * y 2) * (x 6 * y 6) * (x 10 * y 10) := by ring
        _ = x 1*y 0 + x 6*y 0 := by simp only [xy] <;> ring
        _ = _ := by rw [show x 6*y 2*(x 2*y 0) = x 6*y 0 by linear_combination x 6*y 0 * xy 2]
    · rw [p34,m7,hr']
      calc
        _ = (x 0 * y 0) * y 0 * (x 1 * y 1) * (x 2 * y 2) * (x 3 * y 3) * (x 8 * y 8) * x 9 + (x 0 * y 0) * (x 1 * y 1) * (x 2 * y 2) * (x 3 * y 3) * (x 8 * y 8) * (x 9 * y 9) := by ring
        _ = 1+x 9*y 0 := by simp only [xy] <;> ring
        _ = _ := by rw [show x 9*y 1*(x 1*y 0) = x 9*y 0 by linear_combination x 9*y 0 * xy 1]
    · symm
      rw [m0]
      calc
        _ = y 0 * y 0 * y 0 * (x 1 * y 1) * (x 2 * y 2) := by ring
        _ = _ := by simp only [xy] <;> ring
  constructor
  · intro tm
    have u : s 0*s 1*s 2 = t 0*t 1*t 2 := by
      apply inv_injective
      apply Units.ext
      simp only [mul_inv_rev, Units.val_mul]
      rw [show (↑((s 2)⁻¹):R) * (↑((s 1)⁻¹) * ↑((s 0)⁻¹)) = ↑((s 0)⁻¹) * ↑((s 1)⁻¹) * ↑((s 2)⁻¹) by ring,
          show (↑((t 2)⁻¹):R) * (↑((t 1)⁻¹) * ↑((t 0)⁻¹)) = ↑((t 0)⁻¹) * ↑((t 1)⁻¹) * ↑((t 2)⁻¹) by ring]
      exact sm.1.symm.trans tm.1
    have hsr := assembly s hs sm rfl
    have htr := assembly t ht tm (congrArg (fun z : Rˣ => (z : R)) u)
    have a := solve R (m 0) (r*m 1) (r*(-m 2)) (r*m 3) (r*m 4) (r*(-m 5))
      (r*(-m 6)) (r*m 7) (r*m 8) (r*(-m 9)) (r*(-m 10)) (r*m 11)
      (((s 1) : R) * ↑((s 0)⁻¹)) (((s 2) : R) * ↑((s 0)⁻¹)) (((s 3) : R) * ↑((s 2)⁻¹)) (((s 5) : R) * ↑((s 1)⁻¹)) (((s 6) : R) * ↑((s 2)⁻¹)) (((s 9) : R) * ↑((s 1)⁻¹)) (((s 4) : R) * ↑((s 0)⁻¹)) (((s 7) : R) * ↑((s 0)⁻¹)) ((↑((s 0)⁻¹) : R)^3) hsr
    obtain ⟨h1,h2,h3,h5,h6,h9,h4,h7,hρ⟩ := a.2
      (((t 1) : R) * ↑((t 0)⁻¹)) (((t 2) : R) * ↑((t 0)⁻¹)) (((t 3) : R) * ↑((t 2)⁻¹)) (((t 5) : R) * ↑((t 1)⁻¹)) (((t 6) : R) * ↑((t 2)⁻¹)) (((t 9) : R) * ↑((t 1)⁻¹)) (((t 4) : R) * ↑((t 0)⁻¹)) (((t 7) : R) * ↑((t 0)⁻¹)) ((↑((t 0)⁻¹) : R)^3) htr
    let ζ := t 0 / s 0
    have c0 : t 0 = ζ * s 0 := (div_mul_cancel _ _).symm
    have cube : ζ^3 = 1 := by
      have eq : ((t 0)⁻¹)^3 = ((s 0)⁻¹)^3 := Units.ext (by simpa only [pow_succ, pow_zero, Units.val_mul, Units.val_one] using hρ)
      rw [inv_pow, inv_pow] at eq
      dsimp [ζ]
      rw [div_pow, inv_injective eq, div_eq_mul_inv, mul_inv_cancel]
    have scale (i j : Fin 11)
        (hh : ((t i : R) * ↑((t j)⁻¹)) = (s i : R) * ↑((s j)⁻¹)) (hj : t j = ζ * s j) :
        t i = ζ * s i := by
      have ij : t i / t j = s i / s j := Units.ext (by simpa only [div_eq_mul_inv,Units.val_mul] using hh)
      rw [div_eq_div_iff_mul_eq_mul,hj] at ij
      exact mul_right_cancel (ij.trans (by ac_rfl))
    have c1 := scale 1 0 h1 c0
    have c2 := scale 2 0 h2 c0
    have c3 := scale 3 2 h3 c2
    have c4 := scale 4 0 h4 c0
    have c5 := scale 5 1 h5 c1
    have c6 := scale 6 2 h6 c2
    have c7 := scale 7 0 h7 c0
    have c9 := scale 9 1 h9 c1
    have c8 : t 8 = ζ * s 8 := by
      apply Units.ext
      rw [ht.2,Units.val_mul,hs.2,c2,c3,c6,c1,c5]
      simp only [Units.val_mul]
      ring
    have c10 : t 10 = ζ * s 10 := by
      apply Units.ext
      rw [ht.1,Units.val_mul,hs.1,c1,c2,c3]
      simp only [Units.val_mul]
      ring
    rcases ps with ⟨pr0,pr1,pr2,pr3,pr4,pr5,pr6,pm0,pm1,pm2,pm3,pm4,pm5,pm6,pm7,pm8,pm9,pm10⟩
    rcases qt with ⟨qr0,qr1,qr2,qr3,qr4,qr5,qr6,qm0,qm1,qm2,qm3,qm4,qm5,qm6,qm7,qm8,qm9,qm10⟩
    have f1 : q 1 = (ζ : R) * p 1 := by
      rw [← qm0, ← pm0, c0, Units.val_mul]
    have f13 : q 13 = (ζ : R) * p 13 := by
      rw [← qm2, ← pm2, c2, Units.val_mul]
    have f8 : q 8 = (ζ : R) * p 8 := by
      rw [← qm3, ← pm3, c3, Units.val_mul]
    have f10 : q 10 = (ζ : R) * p 10 := by
      rw [← qm4, ← pm4, c4, Units.val_mul]
    have f7 : q 7 = (ζ : R) * p 7 := by
      rw [← qm5, ← pm5, c5, Units.val_mul]
    have f4 : q 4 = (ζ : R) * p 4 := by
      rw [← qm7, ← pm7, c7, Units.val_mul]
    have f12 : q 12 = (ζ : R) * p 12 := by
      rw [← qm8, ← pm8, c8, Units.val_mul]
    have f6 : q 6 = (ζ : R) * p 6 := by
      rw [← qm10, ← pm10, c10, Units.val_mul]
    have eq1 : q 1 + q 3 + q 10 = (ζ : R) * (p 1 + p 3 + p 10) := by
      rw [← qm1, ← pm1, c1, Units.val_mul]
    have f3 : q 3 = (ζ : R) * p 3 := by
      linear_combination eq1 - f1 - f10
    have eq6 : q 1 + q 4 + q 11 = (ζ : R) * (p 1 + p 4 + p 11) := by
      rw [← qm6, ← pm6, c6, Units.val_mul]
    have f11 : q 11 = (ζ : R) * p 11 := by
      linear_combination eq6 - f1 - f4
    have eq9 : q 0 + q 4 + q 8 = (ζ : R) * (p 0 + p 4 + p 8) := by
      rw [← qm9, ← pm9, c9, Units.val_mul]
    have f0 : q 0 = (ζ : R) * p 0 := by
      linear_combination eq9 - f4 - f8
    have f2 : q 2 = (ζ : R) * p 2 := by
      linear_combination qr0 - (ζ : R) * pr0 - f0 - f1 - f3 - f4
    have f5 : q 5 = (ζ : R) * p 5 := by
      linear_combination qr1 - (ζ : R) * pr1 - f0 - f6 - f7 - f8
    have f9 : q 9 = (ζ : R) * p 9 := by
      linear_combination qr2 - (ζ : R) * pr2 - f1 - f5 - f10 - f11
    have f14 : q 14 = (ζ : R) * p 14 := by
      linear_combination qr5 - (ζ : R) * pr5 - f4 - f8 - f11 - f13
    refine ⟨ζ,cube,?_⟩
    intro i
    fin_cases i <;> first | exact f0 | exact f1 | exact f2 | exact f3 | exact f4 | exact f5 | exact f6 | exact f7 | exact f8 | exact f9 | exact f10 | exact f11 | exact f12 | exact f13 | exact f14
  · rintro ⟨ζ,cube,kine⟩
    have sc (i : Fin 11) : t i = ζ * s i := by
      apply Units.ext
      rw [Units.val_mul]
      rcases ps with ⟨pr0,pr1,pr2,pr3,pr4,pr5,pr6,pm0,pm1,pm2,pm3,pm4,pm5,pm6,pm7,pm8,pm9,pm10⟩
      rcases qt with ⟨qr0,qr1,qr2,qr3,qr4,qr5,qr6,qm0,qm1,qm2,qm3,qm4,qm5,qm6,qm7,qm8,qm9,qm10⟩
      fin_cases i
      · change (t 0 : R) = (ζ : R) * (s 0 : R)
        simp only [qm0,pm0,kine]
        <;> ring
      · change (t 1 : R) = (ζ : R) * (s 1 : R)
        simp only [qm1,pm1,kine]
        <;> ring
      · change (t 2 : R) = (ζ : R) * (s 2 : R)
        simp only [qm2,pm2,kine]
        <;> ring
      · change (t 3 : R) = (ζ : R) * (s 3 : R)
        simp only [qm3,pm3,kine]
        <;> ring
      · change (t 4 : R) = (ζ : R) * (s 4 : R)
        simp only [qm4,pm4,kine]
        <;> ring
      · change (t 5 : R) = (ζ : R) * (s 5 : R)
        simp only [qm5,pm5,kine]
        <;> ring
      · change (t 6 : R) = (ζ : R) * (s 6 : R)
        simp only [qm6,pm6,kine]
        <;> ring
      · change (t 7 : R) = (ζ : R) * (s 7 : R)
        simp only [qm7,pm7,kine]
        <;> ring
      · change (t 8 : R) = (ζ : R) * (s 8 : R)
        simp only [qm8,pm8,kine]
        <;> ring
      · change (t 9 : R) = (ζ : R) * (s 9 : R)
        simp only [qm9,pm9,kine]
        <;> ring
      · change (t 10 : R) = (ζ : R) * (s 10 : R)
        simp only [qm10,pm10,kine]
        <;> ring
    have tri (i j k : Fin 11) :
        (↑((t i)⁻¹) : R) * ↑((t j)⁻¹) * ↑((t k)⁻¹) =
        (↑((s i)⁻¹) : R) * ↑((s j)⁻¹) * ↑((s k)⁻¹) := by
      have zz : (↑(ζ⁻¹) : R)^3 = 1 := by
        have e : (ζ⁻¹)^3 = 1 := by rw [inv_pow,cube,inv_one]
        simpa only [pow_succ,pow_zero,Units.val_mul,Units.val_one] using congrArg (fun w : Rˣ => (w : R)) e
      simp only [sc,mul_inv_rev,Units.val_mul]
      linear_combination (↑((s i)⁻¹) : R) * ↑((s j)⁻¹) * ↑((s k)⁻¹) * zz
    dsimp only [reads] at sm ⊢
    simp only [tri]
    exact sm

private def commonRoots : Fin 12 → List (Bool × List ℕ) :=
  let words : Fin 6 → List ℕ := ![[1, 5, 3, 4, 2], [2, 3, 4, 1, 5], [2, 3, 5, 1, 4], [2, 4, 1, 3, 5], [2, 4, 3, 1, 5], [2, 5, 3, 1, 4]]
  let pairs : Fin 12 → Fin 6 × Fin 6 := ![(0,5), (2,4), (0,3), (2,3), (1,5), (1,3), (0,4), (0,1), (4,4), (1,4), (3,4), (4,5)]
  let mask := fun (x : List ℕ) => (x.map (fun i => (2 : ℕ)^i)).sum
  let leaf := fun (x y : List ℕ) => if x = y ∧ x.length = 1 then [(false, ([] : List ℕ))] else []
  let step := fun (f : List ℕ → List ℕ → List (Bool × List ℕ)) (x y : List ℕ) =>
    if x.length = 1 then leaf x y else
    (List.range (x.length - 1)).flatMap fun j =>
      let k := j + 1
      [false,true].flatMap fun rev =>
        let a := if rev then y.drop (y.length - k) else y.take k
        let b := if rev then y.take (y.length - k) else y.drop k
        if mask (x.take k) = mask a then
          (f (x.take k) a).flatMap fun l =>
            (f (x.drop k) b).map fun r =>
              ((rev != l.1) != r.1, (if x.length = 5 then [] else [mask x]) ++ l.2 ++ r.2)
        else []
  let trees := fun (i : Fin 12) =>
    step (step (step (step leaf))) (words (pairs i).1) (words (pairs i).2)
  trees

private theorem flip0 : commonRoots 0 = [(false, [58, 42, 40])] := by decide +kernel
private theorem flip1 : commonRoots 1 = [(false, [58, 42, 34])] := by decide +kernel
private theorem flip2 : commonRoots 2 = [(true, [42, 40, 20]), (true, [58, 42, 40])] := by decide +kernel
private theorem flip3 : commonRoots 3 = [(false, [58, 40, 18]), (false, [58, 42, 40])] := by decide +kernel
private theorem flip4 : commonRoots 4 = [(false, [58, 26, 18])] := by decide +kernel
private theorem flip5 : commonRoots 5 = [(true, [58, 26, 18]), (true, [30, 26, 18])] := by decide +kernel
private theorem flip6 : commonRoots 6 = [(true, [34, 28, 20]), (true, [34, 28, 24]), (true, [42, 34, 20]), (true, [58, 34, 24]), (true, [58, 42, 34])] := by decide +kernel
private theorem flip7 : commonRoots 7 = [(false, [34, 28, 24]), (false, [58, 34, 24])] := by decide +kernel
private theorem flip8 : commonRoots 8 = [(false, [58, 42, 34]), (false, [58, 42, 10]), (false, [58, 24, 34]), (false, [58, 26, 10]), (false, [58, 26, 24]), (false, [20, 42, 34]), (false, [20, 42, 10]), (false, [28, 24, 34]), (false, [28, 20, 34]), (false, [30, 26, 10]), (false, [30, 26, 24]), (false, [30, 20, 10]), (false, [30, 28, 24]), (false, [30, 28, 20])] := by decide +kernel
private theorem flip9 : commonRoots 9 = [(true, [58, 24, 34]), (true, [58, 26, 24]), (true, [28, 24, 34]), (true, [30, 26, 24]), (true, [30, 28, 24])] := by decide +kernel
private theorem flip10 : commonRoots 10 = [(true, [58, 42, 10]), (true, [58, 26, 10]), (true, [20, 42, 10]), (true, [30, 26, 10]), (true, [30, 20, 10])] := by decide +kernel
private theorem flip11 : commonRoots 11 = [(false, [58, 42, 10]), (false, [58, 26, 10])] := by decide +kernel

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6000 in
theorem Conway.Proofs.sixSignedTreeRecovery :
    Conway.Targets.sixSquareCalibration → Conway.Targets.sixSignedTreeRecovery := by
  intro solve
  unfold Conway.Targets.sixSignedTreeRecovery
  intro R _ chart words pairs mask leaf step trees obs p q s t ps qt
  let cut := fun (z : ℕ → Rˣ) => (![z 58, z 42, z 40, z 34, z 20, z 18, z 26, z 30, z 24, z 28, z 10] : Fin 11 → Rˣ)
  let reads := fun (s : Fin 11 → Rˣ) (m : Fin 12 → R) =>
    let v := fun i => (↑((s i)⁻¹) : R)
    let T := fun i j k => v i * v j * v k
    m 0 = T 0 1 2 ∧ m 1 = T 0 1 3 ∧
    -m 2 = m 0 + T 1 4 2 ∧ m 3 = m 0 + T 0 5 2 ∧
    m 4 = T 0 6 5 ∧ -m 5 = m 4 + T 6 7 5 ∧
    -m 6 = m 7 + m 1 + T 1 3 4 + T 9 3 4 ∧
    m 7 = T 0 3 8 + T 9 3 8 ∧
    m 8 = -m 9 - m 10 - m 6 - m 7 + T 9 7 4 ∧
    -m 9 = m 7 + T 0 6 8 + T 6 7 8 + T 9 7 8 ∧
    -m 10 = T 10 4 1 + T 10 6 0 + T 10 4 7 + T 10 6 7 + T 10 1 0 ∧
    m 11 = T 10 1 0 + T 10 6 0
  have treeCalc (z : ℕ → Rˣ) : reads (cut z) (obs z) := by
    let w := fun (k : ℕ) => (↑((z k)⁻¹) : R)
    have h0 : trees 0 = [(false, [58, 42, 40])] := flip0
    have e0 : obs z 0 = (w 58 * w 42 * w 40) := by
      dsimp only [obs]
      rw [h0]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h1 : trees 1 = [(false, [58, 42, 34])] := flip1
    have e1 : obs z 1 = (w 58 * w 42 * w 34) := by
      dsimp only [obs]
      rw [h1]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h2 : trees 2 = [(true, [42, 40, 20]), (true, [58, 42, 40])] := flip2
    have e2 : obs z 2 = (-(w 42 * w 40 * w 20)) + (-(w 58 * w 42 * w 40)) := by
      dsimp only [obs]
      rw [h2]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h3 : trees 3 = [(false, [58, 40, 18]), (false, [58, 42, 40])] := flip3
    have e3 : obs z 3 = (w 58 * w 40 * w 18) + (w 58 * w 42 * w 40) := by
      dsimp only [obs]
      rw [h3]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h4 : trees 4 = [(false, [58, 26, 18])] := flip4
    have e4 : obs z 4 = (w 58 * w 26 * w 18) := by
      dsimp only [obs]
      rw [h4]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h5 : trees 5 = [(true, [58, 26, 18]), (true, [30, 26, 18])] := flip5
    have e5 : obs z 5 = (-(w 58 * w 26 * w 18)) + (-(w 30 * w 26 * w 18)) := by
      dsimp only [obs]
      rw [h5]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h6 : trees 6 = [(true, [34, 28, 20]), (true, [34, 28, 24]), (true, [42, 34, 20]), (true, [58, 34, 24]), (true, [58, 42, 34])] := flip6
    have e6 : obs z 6 = (-(w 34 * w 28 * w 20)) + (-(w 34 * w 28 * w 24)) + (-(w 42 * w 34 * w 20)) + (-(w 58 * w 34 * w 24)) + (-(w 58 * w 42 * w 34)) := by
      dsimp only [obs]
      rw [h6]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h7 : trees 7 = [(false, [34, 28, 24]), (false, [58, 34, 24])] := flip7
    have e7 : obs z 7 = (w 34 * w 28 * w 24) + (w 58 * w 34 * w 24) := by
      dsimp only [obs]
      rw [h7]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h8 : trees 8 = [(false, [58, 42, 34]), (false, [58, 42, 10]), (false, [58, 24, 34]), (false, [58, 26, 10]), (false, [58, 26, 24]), (false, [20, 42, 34]), (false, [20, 42, 10]), (false, [28, 24, 34]), (false, [28, 20, 34]), (false, [30, 26, 10]), (false, [30, 26, 24]), (false, [30, 20, 10]), (false, [30, 28, 24]), (false, [30, 28, 20])] := flip8
    have e8 : obs z 8 = (w 58 * w 42 * w 34) + (w 58 * w 42 * w 10) + (w 58 * w 24 * w 34) + (w 58 * w 26 * w 10) + (w 58 * w 26 * w 24) + (w 20 * w 42 * w 34) + (w 20 * w 42 * w 10) + (w 28 * w 24 * w 34) + (w 28 * w 20 * w 34) + (w 30 * w 26 * w 10) + (w 30 * w 26 * w 24) + (w 30 * w 20 * w 10) + (w 30 * w 28 * w 24) + (w 30 * w 28 * w 20) := by
      dsimp only [obs]
      rw [h8]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h9 : trees 9 = [(true, [58, 24, 34]), (true, [58, 26, 24]), (true, [28, 24, 34]), (true, [30, 26, 24]), (true, [30, 28, 24])] := flip9
    have e9 : obs z 9 = (-(w 58 * w 24 * w 34)) + (-(w 58 * w 26 * w 24)) + (-(w 28 * w 24 * w 34)) + (-(w 30 * w 26 * w 24)) + (-(w 30 * w 28 * w 24)) := by
      dsimp only [obs]
      rw [h9]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h10 : trees 10 = [(true, [58, 42, 10]), (true, [58, 26, 10]), (true, [20, 42, 10]), (true, [30, 26, 10]), (true, [30, 20, 10])] := flip10
    have e10 : obs z 10 = (-(w 58 * w 42 * w 10)) + (-(w 58 * w 26 * w 10)) + (-(w 20 * w 42 * w 10)) + (-(w 30 * w 26 * w 10)) + (-(w 30 * w 20 * w 10)) := by
      dsimp only [obs]
      rw [h10]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    have h11 : trees 11 = [(false, [58, 42, 10]), (false, [58, 26, 10])] := flip11
    have e11 : obs z 11 = (w 58 * w 42 * w 10) + (w 58 * w 26 * w 10) := by
      dsimp only [obs]
      rw [h11]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, Bool.false_eq_true, ite_false, ite_true, w, mul_one, add_zero] <;> ring
    dsimp only [reads]
    simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    have j0 : cut z 0 = z 58 := rfl
    have j1 : cut z 1 = z 42 := rfl
    have j2 : cut z 2 = z 40 := rfl
    have j3 : cut z 3 = z 34 := rfl
    have j4 : cut z 4 = z 20 := rfl
    have j5 : cut z 5 = z 18 := rfl
    have j6 : cut z 6 = z 26 := rfl
    have j7 : cut z 7 = z 30 := rfl
    have j8 : cut z 8 = z 24 := rfl
    have j9 : cut z 9 = z 28 := rfl
    have j10 : cut z 10 = z 10 := rfl
    simp only [j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, w]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | exact True.intro | ring
  have read_unique (a : Fin 11 → Rˣ) (u v : Fin 12 → R) (hu : reads a u) (hv : reads a v) : u = v := by
    rcases hu with ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩
    rcases hv with ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩
    have u0 : u 0 = v 0 := by linear_combination (f0-g0)
    have u1 : u 1 = v 1 := by linear_combination (f1-g1)
    have u2 : u 2 = v 2 := by linear_combination -(f2-g2 + u0)
    have u3 : u 3 = v 3 := by linear_combination (f3-g3 + u0)
    have u4 : u 4 = v 4 := by linear_combination (f4-g4)
    have u5 : u 5 = v 5 := by linear_combination -(f5-g5 + u4)
    have u7 : u 7 = v 7 := by linear_combination (f7-g7)
    have u6 : u 6 = v 6 := by linear_combination -(f6-g6 + u7 + u1)
    have u9 : u 9 = v 9 := by linear_combination -(f9-g9 + u7)
    have u10 : u 10 = v 10 := by linear_combination -(f10-g10)
    have u8 : u 8 = v 8 := by linear_combination (f8-g8 - u9 - u10 - u6 - u7)
    have u11 : u 11 = v 11 := by linear_combination (f11-g11)
    funext i
    fin_cases i <;> first | exact u0 | exact u1 | exact u2 | exact u3 | exact u4 | exact u5 | exact u6 | exact u7 | exact u8 | exact u9 | exact u10 | exact u11
  have core := reduceRoots solve R p q (cut s) (cut t) (obs s) ps qt (treeCalc s)
  rw [← core]
  constructor
  · intro h
    rw [h]
    exact treeCalc t
  · intro h
    exact read_unique (cut t) _ _ h (treeCalc t)
