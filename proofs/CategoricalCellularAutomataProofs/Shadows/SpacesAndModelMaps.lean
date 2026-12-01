import CategoricalCellularAutomataProofs.Models

/-!
# SA-PASS shadow module: Space maps, model maps, and functoriality of space pullback

Claim `cca.spaces-models`, from `Spaces.lean` and `Models.lean`. Separates:
1. Space maps pull back synchronous steps and full time-dependent runs.
2. Model maps commute with synchronous steps and push forward full runs cell-by-cell.
3. Functoriality of `SpaceMap.pullFunctor : CAModel X ⥤ CAModel Y` (commuting space and model maps).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.SpacesAndModelMaps

open CategoryTheory
open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  (∀ {X Y A : Type} {nbrsY : Y → List Y} {nbrsX : X → List X}
      (f : SpaceMap Y X nbrsY nbrsX) (μ : ℕ → X → List A → A) (x : X → A) (n : ℕ),
    step nbrsY (f.pullRule (μ n)) (x ∘ f.φ) = step nbrsX (μ n) x ∘ f.φ ∧
    run nbrsY (fun t => f.pullRule (μ t)) (x ∘ f.φ) n = run nbrsX μ x n ∘ f.φ) ∧
  (∀ {X : Type} {nbrs : X → List X} {M N : CAModel X}
      (F : ModelMap M N) (x : X → M.A) (n : ℕ),
    step nbrs (N.μ n) (F.h ∘ x) = F.h ∘ step nbrs (M.μ n) x ∧
    run nbrs N.μ (F.h ∘ x) n = F.h ∘ run nbrs M.μ x n) ∧
  (∀ {X Y : Type} {nbrsY : Y → List Y} {nbrsX : X → List X}
      (f : SpaceMap Y X nbrsY nbrsX) {M N P : CAModel X}
      (F : ModelMap M N) (G : ModelMap N P),
    (f.pullFunctor.map (𝟙 M) = 𝟙 (f.pullFunctor.obj M)) ∧
    (f.pullFunctor.map (F ≫ G) = f.pullFunctor.map F ≫ f.pullFunctor.map G) ∧
    (f.pullFunctor.map F).h = F.h)

/-- Moving a time-dependent rule along a `SpaceMap` pulls back each step and the full run. -/
abbrev Shadow1 : Prop :=
  ∀ {X Y A : Type} {nbrsY : Y → List Y} {nbrsX : X → List X}
      (f : SpaceMap Y X nbrsY nbrsX) (μ : ℕ → X → List A → A) (x : X → A) (n : ℕ),
    step nbrsY (f.pullRule (μ n)) (x ∘ f.φ) = step nbrsX (μ n) x ∘ f.φ ∧
    run nbrsY (fun t => f.pullRule (μ t)) (x ∘ f.φ) n = run nbrsX μ x n ∘ f.φ

/-- A `ModelMap` commutes with every step and pushes forward runs cell-by-cell. -/
abbrev Shadow2 : Prop :=
  ∀ {X : Type} {nbrs : X → List X} {M N : CAModel X}
      (F : ModelMap M N) (x : X → M.A) (n : ℕ),
    step nbrs (N.μ n) (F.h ∘ x) = F.h ∘ step nbrs (M.μ n) x ∧
    run nbrs N.μ (F.h ∘ x) n = F.h ∘ run nbrs M.μ x n

/-- Pulling models along a `SpaceMap` is functorial and preserves underlying state maps. -/
abbrev Shadow3 : Prop :=
  ∀ {X Y : Type} {nbrsY : Y → List Y} {nbrsX : X → List X}
      (f : SpaceMap Y X nbrsY nbrsX) {M N P : CAModel X}
      (F : ModelMap M N) (G : ModelMap N P),
    (f.pullFunctor.map (𝟙 M) = 𝟙 (f.pullFunctor.obj M)) ∧
    (f.pullFunctor.map (F ≫ G) = f.pullFunctor.map F ≫ f.pullFunctor.map G) ∧
    (f.pullFunctor.map F).h = F.h

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  exact ⟨s1, s2, s3⟩

/-- SA-PASS anchor: `Spaces.lean` and `Models.lean` prove `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨fun f μ x n => ⟨f.step_pullback (μ n) x, f.run_pullback μ x n⟩,
    fun F x n => ⟨F.step_map n x, F.run_map x n⟩, ?_⟩
  intro X Y nbrsY nbrsX f M N P F G
  exact ⟨f.pullFunctor.map_id _, f.pullFunctor.map_comp F G, rfl⟩

end CategoricalCellularAutomataProofs.Shadows.SpacesAndModelMaps
