import CategoricalCellularAutomataProofs.Gluing

/-!
# SA-PASS shadow module: Colimit gluing of configurations and halo-exchange locality

Claim `cca.gluing-halo`, from `Gluing.lean`. Separates:
1. Unique gluing of compatible patch configurations and extensionality on colimit spaces.
2. Halo exchange (`step_restrict`) and patch-interior locality (`step_local`).
3. Uniqueness of the global synchronous step determined by covering patches (`step_eq_of_cover`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.GluingAndHaloExchange

open CategoryTheory Limits
open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  (∀ {J : Type} [SmallCategory J] {F : J ⥤ Type} {c : Cocone F}, IsColimit c → ∀ {A : Type},
    (∀ (xs : ∀ j, F.obj j ⟶ A),
      (∀ {j k : J} (f : j ⟶ k), F.map f ≫ xs k = xs j) →
      ∃! x : c.pt ⟶ A, ∀ j, c.ι.app j ≫ x = xs j) ∧
    (∀ {x y : c.pt ⟶ A}, (∀ j, c.ι.app j ≫ x = c.ι.app j ≫ y) → x = y)) ∧
  (∀ {X P Q A : Type} {nbrs : X → List X} (p : Patch X P Q nbrs) (μ : X → List A → A),
    (∀ (x : X → A) (q : Q), step nbrs μ x (p.f (p.ι q)) = p.step μ (x ∘ p.f) q) ∧
    (∀ {x y : X → A}, x ∘ p.f = y ∘ p.f → ∀ q : Q,
      step nbrs μ x (p.f (p.ι q)) = step nbrs μ y (p.f (p.ι q)))) ∧
  (∀ {X A ι' : Type} {P Q : ι' → Type} {nbrs : X → List X}
      (ps : ∀ k, Patch X (P k) (Q k) nbrs) (μ : X → List A → A),
      (∀ c, ∃ k q, (ps k).f ((ps k).ι q) = c) → ∀ (x y : X → A),
      (∀ k q, y ((ps k).f ((ps k).ι q)) = (ps k).step μ (x ∘ (ps k).f) q) →
      y = step nbrs μ x)

/-- Compatible families of patch configurations glue uniquely on any colimit landscape. -/
abbrev Shadow1 : Prop :=
  ∀ {J : Type} [SmallCategory J] {F : J ⥤ Type} {c : Cocone F}, IsColimit c → ∀ {A : Type},
    (∀ (xs : ∀ j, F.obj j ⟶ A),
      (∀ {j k : J} (f : j ⟶ k), F.map f ≫ xs k = xs j) →
      ∃! x : c.pt ⟶ A, ∀ j, c.ι.app j ≫ x = xs j) ∧
    (∀ {x y : c.pt ⟶ A}, (∀ j, c.ι.app j ≫ x = c.ι.app j ≫ y) → x = y)

/-- Halo exchange: the landscape's step on a patch interior agrees with the patch's step on the restriction. -/
abbrev Shadow2 : Prop :=
  ∀ {X P Q A : Type} {nbrs : X → List X} (p : Patch X P Q nbrs) (μ : X → List A → A)
      (x : X → A) (q : Q),
    step nbrs μ x (p.f (p.ι q)) = p.step μ (x ∘ p.f) q

/-- Any family of patches whose interiors cover the landscape uniquely determines the global step. -/
abbrev Shadow3 : Prop :=
  ∀ {X A ι' : Type} {P Q : ι' → Type} {nbrs : X → List X}
      (ps : ∀ k, Patch X (P k) (Q k) nbrs) (μ : X → List A → A),
      (∀ c, ∃ k q, (ps k).f ((ps k).ι q) = c) → ∀ (x y : X → A),
      (∀ k q, y ((ps k).f ((ps k).ι q)) = (ps k).step μ (x ∘ (ps k).f) q) →
      y = step nbrs μ x

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := by
  intro hc _ _ _ _ _ p μ x q
  exact (hc.2.1 p μ).1 x q
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨s1, ?_, s3⟩
  intro X P Q A nbrs p μ
  refine ⟨s2 p μ, ?_⟩
  intro x y h q
  rw [s2 p μ x q, s2 p μ y q, h]

/-- SA-PASS anchor: `Gluing.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨fun hc => ⟨fun xs hcompat => exists_unique_glued_config hc xs hcompat,
     fun h => glued_config_ext hc h⟩,
   fun p μ => ⟨fun x q => step_restrict p μ x q, fun h q => step_local p μ h q⟩,
   fun ps μ cover x y hy => step_eq_of_cover ps μ cover x y hy⟩

end CategoricalCellularAutomataProofs.Shadows.GluingAndHaloExchange
