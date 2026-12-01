import CategoricalCellularAutomataProofs.Configurations

/-!
# SA-PASS shadow module: Configuration shifts and contravariant pullbacks

Claim `cca.shifts-pullbacks`, from `Configurations.lean`. Separates:
1. Left monoid action laws for `shift` (`shift_one`, `shift_shift`).
2. Contravariant functoriality of `pullback` (`pullback_id`, `pullback_comp`).
3. Equivariance intertwining of `pullback` and `shift` (`pullback_shift`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.ShiftsAndPullbacks

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  (∀ {G A : Type} [Monoid G] (g g' : G) (x : Config G A),
    shift (1 : G) x = x ∧ shift g (shift g' x) = shift (g * g') x) ∧
  (∀ {G H K A : Type} [MulOneClass K] [MulOneClass H] [MulOneClass G]
      (φ : H →* G) (ψ : K →* H) (x : Config G A),
    pullback (MonoidHom.id G) x = x ∧
    pullback (φ.comp ψ) x = pullback ψ (pullback φ x)) ∧
  (∀ {G H A : Type} [Monoid H] [Monoid G] (φ : H →* G) (h : H) (x : Config G A),
    pullback φ (shift (φ h) x) = shift h (pullback φ x))

/-- Shifts form a left monoid action `(1 · x) = x` and `(g · (g' · x)) = (g * g') · x`. -/
abbrev Shadow1 : Prop :=
  ∀ {G A : Type} [Monoid G] (g g' : G) (x : G → A),
    shift (1 : G) x = x ∧ shift g (shift g' x) = shift (g * g') x

/-- Pullback along monoid homomorphisms satisfies identity and contravariant composition. -/
abbrev Shadow2 : Prop :=
  ∀ {G H K A : Type} [MulOneClass K] [MulOneClass H] [MulOneClass G]
      (φ : H →* G) (ψ : K →* H) (x : G → A),
    pullback (MonoidHom.id G) x = x ∧
    pullback (φ.comp ψ) x = pullback ψ (pullback φ x)

/-- Pullback along `φ` intertwines `φ h`-shifts on `G` with `h`-shifts on `H`. -/
abbrev Shadow3 : Prop :=
  ∀ {G H A : Type} [Monoid H] [Monoid G] (φ : H →* G) (h : H) (x : G → A),
    pullback φ (shift (φ h) x) = shift h (pullback φ x)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  exact ⟨s1, s2, s3⟩

/-- SA-PASS anchor: `Configurations.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun g g' x => ⟨shift_one x, shift_shift g g' x⟩,
   fun φ ψ x => ⟨pullback_id x, pullback_comp φ ψ x⟩,
   fun φ h x => pullback_shift φ h x⟩

end CategoricalCellularAutomataProofs.Shadows.ShiftsAndPullbacks
