import CategoricalCellularAutomataProofs.CurtisHedlundLyndon

/-!
# SA-PASS shadow module: Curtis-Hedlund-Lyndon theorem (uniform and finite-monoid forms)

Claim `cca.curtis-hedlund-lyndon`, from `CurtisHedlundLyndon.lean`. Splits the uniform
bidirectional Curtis-Hedlund-Lyndon equivalence into its forward and converse shadows, plus
the finite-monoid characterisation:
1. Forward: every cellular automaton is shift-equivariant and locally determined at `1` on a `Finset`.
2. Converse (uniform): shift-equivariance + finite locality implies `IsCA` for nonempty alphabets.
3. Finite monoids: `IsCA G f ↔ ∀ g x, f (shift g x) = shift g (f x)`.
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.CurtisHedlundLyndon

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  (∀ {G A B : Type} [Monoid G] [DecidableEq G] [Nonempty A] (f : Config G A → Config G B),
    IsCA G f ↔ (∀ g x, f (shift g x) = shift g (f x)) ∧ ∃ S : Finset G, LocalAt S f) ∧
  (∀ {G A B : Type} [Monoid G] [Finite G] (f : Config G A → Config G B),
    IsCA G f ↔ ∀ g x, f (shift g x) = shift g (f x))

/-- Forward CHL: every cellular automaton is shift-equivariant and depends only on a finite set at `1`. -/
abbrev Shadow1 : Prop :=
  ∀ {G A B : Type} [Monoid G] [DecidableEq G] [Nonempty A] (f : Config G A → Config G B),
    IsCA G f → (∀ g x, f (shift g x) = shift g (f x)) ∧ ∃ S : Finset G, LocalAt S f

/-- Converse CHL: over any monoid with nonempty alphabet, shift-equivariance and finite locality imply `IsCA`. -/
abbrev Shadow2 : Prop :=
  ∀ {G A B : Type} [Monoid G] [DecidableEq G] [Nonempty A] (f : Config G A → Config G B),
    (∀ g x, f (shift g x) = shift g (f x)) → (∃ S : Finset G, LocalAt S f) → IsCA G f

/-- Finite-monoid CHL: over a finite monoid, `IsCA G f` is equivalent to shift-equivariance alone. -/
abbrev Shadow3 : Prop :=
  ∀ {G A B : Type} [Monoid G] [Finite G] (f : Config G A → Config G B),
    IsCA G f ↔ ∀ g x, f (shift g x) = shift g (f x)

theorem forward1 : Candidate → Shadow1 := fun hc _ _ _ _ _ _ f hf => (hc.1 f).mp hf
theorem forward2 : Candidate → Shadow2 := fun hc _ _ _ _ _ _ f hs hl => (hc.1 f).mpr ⟨hs, hl⟩
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨?_, s3⟩
  intro G A B _ _ _ f
  exact ⟨s1 f, fun ⟨hs, hl⟩ => s2 f hs hl⟩

/-- SA-PASS anchor: `CurtisHedlundLyndon.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun f => isCA_iff_shift_comm_and_local f, fun f => isCA_iff_shift_comm f⟩

end CategoricalCellularAutomataProofs.Shadows.CurtisHedlundLyndon
