import MaxwellLean.Heaviside

/-!
# Non-vacuity: the structures have models

The field-free state (all quantities zero, `μ = k = 1`, `ρ = 0`) satisfies all twenty 1865
equations and the corrected system, so the hypotheses of the main theorems (including
`μ ≠ 0`, `k ≠ 0`, `v = 0`) are jointly satisfiable.
-/

noncomputable section

namespace Maxwell

/-- The field-free state, as a solution of (A)–(F). -/
def MaxwellAF.vacuum : MaxwellAF where
  μ := 1
  F := 0
  G := 0
  H := 0
  α := 0
  β := 0
  γ := 0
  P := 0
  Q := 0
  R := 0
  Ψ := 0
  vx := 0
  vy := 0
  vz := 0
  F_smooth := contDiff_const
  G_smooth := contDiff_const
  H_smooth := contDiff_const
  Ψ_smooth := contDiff_const
  eqB_α := fun _ => by simp
  eqB_β := fun _ => by simp
  eqB_γ := fun _ => by simp
  eqD_P := fun _ => by simp
  eqD_Q := fun _ => by simp
  eqD_R := fun _ => by simp
  k := 1
  ρ := 0
  p := 0
  q := 0
  r := 0
  p' := 0
  q' := 0
  r' := 0
  f := 0
  g := 0
  h := 0
  e := 0
  eqA_p := fun _ => by simp
  eqA_q := fun _ => by simp
  eqA_r := fun _ => by simp
  eqC_p := fun _ => by simp
  eqC_q := fun _ => by simp
  eqC_r := fun _ => by simp
  eqE_P := fun _ => by simp
  eqE_Q := fun _ => by simp
  eqE_R := fun _ => by simp
  eqF_P := fun _ => by simp
  eqF_Q := fun _ => by simp
  eqF_R := fun _ => by simp

/-- The field-free state satisfies all twenty 1865 equations. -/
def Maxwell1865Full.vacuum : Maxwell1865Full where
  toMaxwellAF := MaxwellAF.vacuum
  eqG := fun _ => by simp [MaxwellAF.vacuum]
  eqH := fun _ => by simp [MaxwellAF.vacuum]

/-- The field-free state satisfies the corrected system. -/
def Maxwell1873.vacuum : Maxwell1873 where
  toMaxwellAF := MaxwellAF.vacuum
  eqG' := fun _ => by simp [MaxwellAF.vacuum]

example : Maxwell1873.vacuum.v = 0 ∧ Maxwell1873.vacuum.μ ≠ 0 ∧ Maxwell1873.vacuum.k ≠ 0 :=
  ⟨rfl, one_ne_zero, one_ne_zero⟩

end Maxwell
