import CategoricalCellularAutomataProofs.CellularAutomata

/-!
# SA-PASS shadow module: Cellular automata equivariance, identity, composition, and pairing

Claim `cca.ca-algebra`, from `CellularAutomata.lean`. Separates:
1. Shift-equivariance of every cellular automaton and determination of equivariant maps at `1`.
2. Equality-at-identity characterisation (`ca_eq_iff`) and the identity automaton (`ca_id`).
3. Composition over product memory sets (`ca_comp`) and composite shift-equivariance (`ca_comp_shift`).
4. Pairing of two cellular automata over the disjoint union of their memory sets (`ca_pair`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.CellularAutomataAlgebra

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  ((∀ {G A B I : Type} [Monoid G] (S : I → G) (μ : (I → A) → B) (g : G) (x : Config G A),
      ca S μ (shift g x) = shift g (ca S μ x)) ∧
   (∀ {G A B : Type} [Monoid G] (σ τ : Config G A → Config G B),
      (∀ g x, σ (shift g x) = shift g (σ x)) →
      (∀ g x, τ (shift g x) = shift g (τ x)) →
      (∀ x, σ x 1 = τ x 1) → σ = τ)) ∧
  ((∀ {G A B I J : Type} [Monoid G] {S : I → G} {T : J → G} {μ : (I → A) → B} {ν : (J → A) → B},
      ca S μ = ca T ν ↔ ∀ x, ca S μ x 1 = ca T ν x 1) ∧
   (∀ {G A : Type} [Monoid G] (x : Config G A),
      ca (fun _ : Unit => (1 : G)) (fun p => p ()) x = x)) ∧
  (∀ {G A B C I J : Type} [Monoid G] (S : I → G) (μ : (I → B) → C)
      (T : J → G) (ν : (J → A) → B) (g : G) (x : Config G A),
    ca S μ (ca T ν x) =
      ca (fun p : I × J => T p.2 * S p.1) (fun q => μ (fun i => ν (fun j => q (i, j)))) x ∧
    ca S μ (ca T ν (shift g x)) = shift g (ca S μ (ca T ν x))) ∧
  (∀ {G A B C I J : Type} [Monoid G] (S : I → G) (μ : (I → A) → B)
      (T : J → G) (ν : (J → A) → C) (x : Config G A) (g : G),
    ca (Sum.elim S T) (fun p => (μ (fun i => p (Sum.inl i)), ν (fun j => p (Sum.inr j)))) x g =
      (ca S μ x g, ca T ν x g))

/-- Shift-equivariance of `ca` and uniqueness of shift-equivariant maps agreeing at `1`. -/
abbrev Shadow1 : Prop :=
  (∀ {G A B I : Type} [Monoid G] (S : I → G) (μ : (I → A) → B) (g : G) (x : G → A),
    ca S μ (shift g x) = shift g (ca S μ x)) ∧
  (∀ {G A B : Type} [Monoid G] (σ τ : (G → A) → (G → B)),
    (∀ g x, σ (shift g x) = shift g (σ x)) →
    (∀ g x, τ (shift g x) = shift g (τ x)) →
    (∀ x, σ x 1 = τ x 1) → σ = τ)

/-- The identity map is a cellular automaton with memory set `{1}`. -/
abbrev Shadow2 : Prop :=
  ∀ {G A : Type} [Monoid G] (x : G → A),
    ca (fun _ : Unit => (1 : G)) (fun p => p ()) x = x

/-- Composition of cellular automata yields a cellular automaton on the product memory set `T S`. -/
abbrev Shadow3 : Prop :=
  ∀ {G A B C I J : Type} [Monoid G] (S : I → G) (μ : (I → B) → C)
      (T : J → G) (ν : (J → A) → B) (x : G → A),
    ca S μ (ca T ν x) =
      ca (fun p : I × J => T p.2 * S p.1) (fun q => μ (fun i => ν (fun j => q (i, j)))) x

/-- Pairing two cellular automata yields a cellular automaton on the disjoint union of memory sets. -/
abbrev Shadow4 : Prop :=
  ∀ {G A B C I J : Type} [Monoid G] (S : I → G) (μ : (I → A) → B)
      (T : J → G) (ν : (J → A) → C) (x : G → A) (g : G),
    ca (Sum.elim S T) (fun p => (μ (fun i => p (Sum.inl i)), ν (fun j => p (Sum.inr j)))) x g =
      (ca S μ x g, ca T ν x g)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1.2
theorem forward3 : Candidate → Shadow3 := by
  intro hc _ _ _ _ _ _ _ S μ T ν x
  exact (hc.2.2.1 S μ T ν 1 x).1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro s1 s2 s3 s4
  refine ⟨s1, ⟨?_, s2⟩, ?_, s4⟩
  · intro G A B I J _ S T μ ν
    constructor
    · intro h x; rw [h]
    · intro h
      exact s1.2 (ca S μ) (ca T ν) (fun g x => s1.1 S μ g x) (fun g x => s1.1 T ν g x) h
  · intro G A B C I J _ S μ T ν g x
    refine ⟨s3 S μ T ν x, ?_⟩
    rw [s1.1 T ν g x, s1.1 S μ g (ca T ν x)]

/-- SA-PASS anchor: `CellularAutomata.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨⟨fun S μ g x => ca_shift S μ g x,
    fun σ τ hσ hτ h => eq_of_apply_one σ τ hσ hτ h⟩,
   ⟨ca_eq_iff, fun x => ca_id x⟩,
   fun S μ T ν g x => ⟨ca_comp S μ T ν x, ca_comp_shift S μ T ν g x⟩,
   fun S μ T ν x g => ca_pair S μ T ν x g⟩

end CategoricalCellularAutomataProofs.Shadows.CellularAutomataAlgebra
