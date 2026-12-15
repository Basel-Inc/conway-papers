import ConwayLane.DoubleCopy.Lemmas

set_option maxHeartbeats 900000 in
theorem Conway.Proofs.sixSquareCalibration : Conway.Targets.sixSquareCalibration := by
  unfold Conway.Targets.sixSquareCalibration
  intro R _ m05 U24 U03 U23 U15 U13 U04 U01 U44 U14 U34 U45 fit
    P w a b c d u v ρ good D E
  have uniq {f g z : R} (hf : f*z = 1) (hg : g*z = 1) : f = g := by
    calc
      f = f*(g*z) := by rw [hg,mul_one]
      _ = g*(f*z) := by ring
      _ = g := by rw [hf,mul_one]
  rcases good with ⟨ha,hu,hb,hc,hv,hd,hw,hP,hQ,hρ⟩
  have one : E*P + a*d*U01*D*(P-(1+a)*w) = 1 := by
    dsimp [D,E]
    linear_combination a*d*U01*hP + hQ
  refine ⟨one,?_⟩
  intro X y h i j k r s σ alt
  rcases alt with ⟨hh,hr,hi,hj,hs,hk,hy,hX,hY,hσ⟩
  have ha' := uniq hh ha
  have hu' := uniq hr hu
  have hb' := uniq hi hb
  subst h r i
  have hc' := uniq hj hc
  have hd' := uniq hk hd
  subst j k
  have hv' := uniq hs hv
  subst s
  rw [← hw] at hy
  subst y
  have pole : D*(X-P) = 0 := by
    dsimp [D]
    linear_combination hX - hP
  have rest : E*(X-P) = 0 := by
    dsimp [E]
    linear_combination hY - hQ
  have heq : X = P := by
    apply sub_eq_zero.mp
    calc
      X-P = (E*P+a*d*U01*D*(P-(1+a)*w))*(X-P) := by rw [one,one_mul]
      _ = P*(E*(X-P)) + a*d*U01*(P-(1+a)*w)*(D*(X-P)) := by ring
      _ = 0 := by rw [pole,rest,mul_zero,mul_zero,add_zero]
  subst X
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hσ.trans hρ.symm⟩

