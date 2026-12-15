import ConwayLane.DoubleCopy.Lemmas

theorem Conway.Proofs.fiveBlindFibres : Conway.Targets.fiveBlindFibres := by
  intro R _ t T x y z X Y Z good M h H
  have tors (c : Rˣ) (ht : T = (c : R)*t) :
      ((c : R)^2-1)*t = 0 ↔ T = (↑(c⁻¹) : R)*t := by
    rw [ht, ← c.isUnit.mul_right_inj (b := ((c : R)*t)) (c := ((↑(c⁻¹) : R)*t))]
    constructor <;> intro e
    · have e' : (c : R)^2*t=t := by linear_combination e
      rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, ← pow_two, e']
    · rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at e
      linear_combination e
  constructor
  · intro hm
    let g := fun i => X i / x i
    let l := fun i => y i / Y i
    have mix (i j : Fin 3)
        (he : (↑((x i * y j)⁻¹) : R) = ↑((X i * Y j)⁻¹)) : g i = l j := by
      have hx : x i * y j = X i * Y j := inv_injective (Units.ext he)
      dsimp [g,l]
      rw [div_eq_div_iff_mul_eq_mul, ← hx, mul_comm]
    have eq : (g 0=l 1) ∧ (g 0=l 2) ∧ (g 1=l 0) ∧ (g 1=l 2) ∧
        (g 2=l 0) ∧ (g 2=l 1) := by
      simp only [M,List.cons.injEq,neg_inj] at hm
      exact ⟨mix 0 1 hm.2.2.2.2.2.2.1, mix 0 2 hm.2.2.2.2.1,
        mix 1 0 hm.2.2.2.2.2.2.2.2.2.2.2.1,
        mix 1 2 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        mix 2 0 hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        mix 2 1 hm.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    let c := g 0
    have gx (i : Fin 3) : g i = c := by
      dsimp only [c]
      fin_cases i <;> simp <;> grind
    have gy (i : Fin 3) : l i = c := by
      dsimp only [c]
      fin_cases i <;> simp <;> grind
    have hx (i : Fin 3) : X i = c * x i := (div_eq_iff_eq_mul).mp (gx i)
    have hy (i : Fin 3) : Y i = c⁻¹ * y i := by
      have h0 : y i = c * Y i := (div_eq_iff_eq_mul).mp (gy i)
      rw [h0, inv_mul_cancel_left]
    have hs (u : Rˣ) (a b : Fin 3 → Rˣ) (ha : ∑ i, (a i : R) = -t)
        (hb : ∑ i, (b i : R) = -T) (he : ∀ i, b i = u * a i) : T = (u : R) * t := by
      simp only [he, Units.val_mul, ← Finset.mul_sum, ha, mul_neg, neg_inj] at hb
      exact hb.symm
    have ht := hs c x X h.1 H.1 hx
    exact ⟨c,ht,(tors c ht).mpr (hs _ y Y h.2.1 H.2.1 hy),fun i => ⟨hx i,hy i⟩⟩
  · rintro ⟨c,ht,hk,hxy⟩
    have hf := (tors c ht).mp hk
    have hU (i j : Fin 3) : X i * Y j = x i * y j := by
      rw [(hxy i).1,(hxy j).2,mul_mul_mul_comm,mul_inv_cancel,one_mul]
    have hW (i : Fin 3) :
        ((↑((X i)⁻¹) : R) + ↑((Y i)⁻¹)) * ↑((Z i)⁻¹) =
        ((↑((x i)⁻¹) : R) + ↑((y i)⁻¹)) * ↑((z i)⁻¹) := by
      have help (a b d : Rˣ) :
          ((↑(a⁻¹) : R) + ↑(b⁻¹)) * ↑(d⁻¹) * ↑(a*b) * ↑d = (a : R)+↑b := by
        rw [Units.val_mul]
        linear_combination (↑b * ↑(d⁻¹) * ↑d : R) * (Units.inv_mul a) +
          (↑a * ↑(d⁻¹) * ↑d : R) * (Units.inv_mul b) +
          ((a : R)+↑b) * (Units.inv_mul d)
      apply (x i * y i).isUnit.mul_left_inj.mp
      apply (Z i).isUnit.mul_left_inj.mp
      apply (z i).isUnit.mul_left_inj.mp
      rw [← hU i i, help, hU i i, mul_right_comm _ (Z i : R),help,
        h.2.2, H.2.2,(hxy i).1,(hxy i).2,Units.val_mul,Units.val_mul]
      linear_combination -(x i : R) * ht - (y i : R) * hf
    simp only [M,hU,hW]

