import CategoricalCellularAutomataProofs.Generalized

/-!
# SA-PASS shadow module: Generalised cellular automata, pullback commutation, and composition

Claim `cca.generalized-ca`, from `Generalized.lean`. Separates:
1. Factorisation `gca φ S μ = pullback φ ∘ ca S μ` and specialisation at `MonoidHom.id`.
2. Pullback commutation with local rules (`pullback_ca`, `gca_map_eq_ca_pullback`) and shift intertwining (`gca_shift`).
3. Composition of generalised cellular automata along `φ.comp ψ` (`gca_comp`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.GeneralizedCAAndPullback

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  ((∀ {G H A B I : Type} [Monoid G] [Monoid H] (φ : H →* G) (S : I → G)
      (μ : (I → A) → B) (x : Config G A),
      gca φ S μ x = pullback φ (ca S μ x)) ∧
   (∀ {G A B I : Type} [Monoid G] (S : I → G) (μ : (I → A) → B) (x : Config G A),
      gca (MonoidHom.id G) S μ x = ca S μ x)) ∧
  ((∀ {G H A B I : Type} [Monoid G] [Monoid H] (φ : H →* G) (S : I → H)
      (μ : (I → A) → B) (x : Config G A),
      pullback φ (ca (fun i => φ (S i)) μ x) = ca S μ (pullback φ x) ∧
      gca φ (fun i => φ (S i)) μ x = ca S μ (pullback φ x)) ∧
   (∀ {G H A B I : Type} [Monoid G] [Monoid H] (φ : H →* G) (S : I → G)
      (μ : (I → A) → B) (h : H) (x : Config G A),
      gca φ S μ (shift (φ h) x) = shift h (gca φ S μ x))) ∧
  (∀ {G H K A B C I J : Type} [Monoid G] [Monoid H] [Monoid K]
      (φ : H →* G) (S : I → G) (μ : (I → A) → B)
      (ψ : K →* H) (T : J → H) (ν : (J → B) → C) (x : Config G A),
    gca ψ T ν (gca φ S μ x) =
      gca (φ.comp ψ) (fun p : J × I => S p.2 * φ (T p.1))
        (fun q => ν (fun j => μ (fun i => q (j, i)))) x)

/-- Factorisation `T = φ* ∘ τ` and recovery of ordinary CAs over `MonoidHom.id`. -/
abbrev Shadow1 : Prop :=
  (∀ {G H A B I : Type} [Monoid G] [Monoid H] (φ : H →* G) (S : I → G)
      (μ : (I → A) → B) (x : G → A),
    gca φ S μ x = pullback φ (ca S μ x)) ∧
  (∀ {G A B I : Type} [Monoid G] (S : I → G) (μ : (I → A) → B) (x : G → A),
    gca (MonoidHom.id G) S μ x = ca S μ x)

/-- Pullback commutes with pushed-forward memory sets and intertwines shifts along `φ`. -/
abbrev Shadow2 : Prop :=
  (∀ {G H A B I : Type} [Monoid G] [Monoid H] (φ : H →* G) (S : I → H)
      (μ : (I → A) → B) (x : G → A),
    pullback φ (ca (fun i => φ (S i)) μ x) = ca S μ (pullback φ x)) ∧
  (∀ {G H A B I : Type} [Monoid G] [Monoid H] (φ : H →* G) (S : I → G)
      (μ : (I → A) → B) (h : H) (x : G → A),
    gca φ S μ (shift (φ h) x) = shift h (gca φ S μ x))

/-- Generalised CAs compose along `φ.comp ψ` with memory set `S i * φ (T j)`. -/
abbrev Shadow3 : Prop :=
  ∀ {G H K A B C I J : Type} [Monoid G] [Monoid H] [Monoid K]
      (φ : H →* G) (S : I → G) (μ : (I → A) → B)
      (ψ : K →* H) (T : J → H) (ν : (J → B) → C) (x : G → A),
    gca ψ T ν (gca φ S μ x) =
      gca (φ.comp ψ) (fun p : J × I => S p.2 * φ (T p.1))
        (fun q => ν (fun j => μ (fun i => q (j, i)))) x

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 :=
  fun hc => ⟨fun φ S μ x => (hc.2.1.1 φ S μ x).1, hc.2.1.2⟩
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨s1, ⟨?_, s2.2⟩, s3⟩
  intro G H A B I _ _ φ S μ x
  refine ⟨s2.1 φ S μ x, ?_⟩
  rw [s1.1 φ (fun i => φ (S i)) μ x, s2.1 φ S μ x]

/-- SA-PASS anchor: `Generalized.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨⟨fun φ S μ x => gca_eq_pullback_ca φ S μ x, fun S μ x => gca_id S μ x⟩,
   ⟨fun φ S μ x => ⟨pullback_ca φ S μ x, gca_map_eq_ca_pullback φ S μ x⟩,
    fun φ S μ h x => gca_shift φ S μ h x⟩,
   fun φ S μ ψ T ν x => gca_comp φ S μ ψ T ν x⟩

end CategoricalCellularAutomataProofs.Shadows.GeneralizedCAAndPullback
