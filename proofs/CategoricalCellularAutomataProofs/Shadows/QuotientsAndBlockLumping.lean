import CategoricalCellularAutomataProofs.Quotients

/-!
# SA-PASS shadow module: Model quotients, callbacks, whole-step lifting, and block lumpings

Claim `cca.quotients-lumping`, from `Quotients.lean`. Decomposes quotient dynamics into
four atomic shadows:
1. Rule descent iff existence, uniqueness, section independence, and universal quotient factorisation.
2. Callback descent iff existence, uniqueness, quotient run with callback, and erased-run invariance.
3. Whole-step quotient runs, uniqueness, compatibility with separate lifting, and strict separation (`wholeStep_strictly_more`).
4. Block-model maps and block-lumping quotients (`BlockMap.blockRun_map`, `BlockLumping`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.QuotientsAndBlockLumping

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  (∀ {X : Type} {M N : CAModel X} {B : Type} (q : Lumping M B),
    (q.Descends ↔ ∃ μ' : ℕ → X → List B → B, ∀ t c l, q.h (M.μ t c l) = μ' t c (l.map q.h)) ∧
    (∀ {μ' : ℕ → X → List B → B}, (∀ t c l, q.h (M.μ t c l) = μ' t c (l.map q.h)) → μ' = q.model.μ) ∧
    (∀ (q' : Lumping M B), q'.h = q.h → q.Descends → q'.model.μ = q.model.μ) ∧
    (∀ (hd : q.Descends) (F : ModelMap M N) (hF : ∀ a a', q.h a = q.h a' → F.h a = F.h a'),
      (q.map hd).comp (q.lift F hF) = F ∧
      ∀ (G : ModelMap q.model N), (q.map hd).comp G = F → G = q.lift F hF)) ∧
  (∀ {X : Type} {nbrs : X → List X} {M : CAModel X} {B : Type} (q : Lumping M B)
      (κ : ℕ → (X → M.A) → X → M.A),
    (q.CallbackDescends κ ↔ ∃ κ' : ℕ → (X → B) → X → B, ∀ n x, q.h ∘ κ n x = κ' n (q.h ∘ x)) ∧
    (∀ {κ' : ℕ → (X → B) → X → B}, (∀ n x, q.h ∘ κ n x = κ' n (q.h ∘ x)) → κ' = q.liftCallback κ) ∧
    (q.Descends → q.CallbackDescends κ → ∀ (x : X → M.A) (n : ℕ),
      runWith nbrs q.model.μ (q.liftCallback κ) (q.h ∘ x) n = q.h ∘ runWith nbrs M.μ κ x n ∧
      q.h ∘ runWith nbrs M.μ (fun n y => q.s ∘ (q.h ∘ κ n y)) (q.s ∘ (q.h ∘ x)) n =
        q.h ∘ runWith nbrs M.μ κ x n)) ∧
  ((∀ {X : Type} {nbrs : X → List X} {M : CAModel X} {B : Type} (q : Lumping M B)
      (κ : ℕ → (X → M.A) → X → M.A),
      (q.CallbackDescends (wholeStep nbrs M.μ κ) → ∀ (x : X → M.A) (n : ℕ),
        iterateStep (q.liftCallback (wholeStep nbrs M.μ κ)) (q.h ∘ x) n =
          q.h ∘ runWith nbrs M.μ κ x n) ∧
      (∀ {G' : ℕ → (X → B) → X → B},
        (∀ n x, q.h ∘ wholeStep nbrs M.μ κ n x = G' n (q.h ∘ x)) →
        G' = q.liftCallback (wholeStep nbrs M.μ κ)) ∧
      (q.CallbackDescends κ →
        q.liftCallback (wholeStep nbrs M.μ κ) = wholeStep nbrs q.model.μ (q.liftCallback κ)) ∧
      (q.Descends → q.CallbackDescends κ → q.CallbackDescends (wholeStep nbrs M.μ κ))) ∧
   (∃ κ : ℕ → (PUnit.{1} → Bool × Bool) → PUnit.{1} → Bool × Bool,
      scratchLumping.Descends ∧ ¬ scratchLumping.CallbackDescends κ ∧
      scratchLumping.CallbackDescends (wholeStep (fun c => [c]) scratchModel.μ κ))) ∧
  (∀ {X K ι : Type} {M N : BlockModel K ι} {B : Type}
      (F : BlockMap M N) (q : BlockLumping M B) (e : ℕ → X ≃ K × ι),
    (∀ (x : X → M.A) (n : ℕ), blockRun e N.f (F.h ∘ x) n = F.h ∘ blockRun e M.f x n) ∧
    (q.Descends ↔ ∃ g : ℕ → K → (ι → B) → ι → B, ∀ t k b, q.h ∘ M.f t k b = g t k (q.h ∘ b)) ∧
    (∀ {g : ℕ → K → (ι → B) → ι → B}, (∀ t k b, q.h ∘ M.f t k b = g t k (q.h ∘ b)) → g = q.model.f) ∧
    (q.Descends → ∀ (x : X → M.A) (n : ℕ),
      blockRun e q.model.f (q.h ∘ x) n = q.h ∘ blockRun e M.f x n))

/-- Rule descent equivalence, uniqueness, section independence, and universal quotient factorisation. -/
abbrev Shadow1 : Prop :=
  ∀ {X : Type} {M N : CAModel X} {B : Type} (q : Lumping M B),
    (q.Descends ↔ ∃ μ' : ℕ → X → List B → B, ∀ t c l, q.h (M.μ t c l) = μ' t c (l.map q.h)) ∧
    (∀ {μ' : ℕ → X → List B → B}, (∀ t c l, q.h (M.μ t c l) = μ' t c (l.map q.h)) → μ' = q.model.μ) ∧
    (∀ (q' : Lumping M B), q'.h = q.h → q.Descends → q'.model.μ = q.model.μ) ∧
    (∀ (hd : q.Descends) (F : ModelMap M N) (hF : ∀ a a', q.h a = q.h a' → F.h a = F.h a'),
      (q.map hd).comp (q.lift F hF) = F ∧
      ∀ (G : ModelMap q.model N), (q.map hd).comp G = F → G = q.lift F hF)

/-- Callback descent equivalence, uniqueness, quotient callback runs, and erased-run agreement. -/
abbrev Shadow2 : Prop :=
  ∀ {X : Type} {nbrs : X → List X} {M : CAModel X} {B : Type} (q : Lumping M B)
      (κ : ℕ → (X → M.A) → X → M.A),
    (q.CallbackDescends κ ↔ ∃ κ' : ℕ → (X → B) → X → B, ∀ n x, q.h ∘ κ n x = κ' n (q.h ∘ x)) ∧
    (∀ {κ' : ℕ → (X → B) → X → B}, (∀ n x, q.h ∘ κ n x = κ' n (q.h ∘ x)) → κ' = q.liftCallback κ) ∧
    (q.Descends → q.CallbackDescends κ → ∀ (x : X → M.A) (n : ℕ),
      runWith nbrs q.model.μ (q.liftCallback κ) (q.h ∘ x) n = q.h ∘ runWith nbrs M.μ κ x n ∧
      q.h ∘ runWith nbrs M.μ (fun n y => q.s ∘ (q.h ∘ κ n y)) (q.s ∘ (q.h ∘ x)) n =
        q.h ∘ runWith nbrs M.μ κ x n)

/-- Whole-step lifting extends separate lifting, preserves runs uniquely, and is strictly more general. -/
abbrev Shadow3 : Prop :=
  (∀ {X : Type} {nbrs : X → List X} {M : CAModel X} {B : Type} (q : Lumping M B)
      (κ : ℕ → (X → M.A) → X → M.A),
    (q.CallbackDescends (wholeStep nbrs M.μ κ) → ∀ (x : X → M.A) (n : ℕ),
      iterateStep (q.liftCallback (wholeStep nbrs M.μ κ)) (q.h ∘ x) n =
        q.h ∘ runWith nbrs M.μ κ x n) ∧
    (∀ {G' : ℕ → (X → B) → X → B},
      (∀ n x, q.h ∘ wholeStep nbrs M.μ κ n x = G' n (q.h ∘ x)) →
      G' = q.liftCallback (wholeStep nbrs M.μ κ)) ∧
    (q.CallbackDescends κ →
      q.liftCallback (wholeStep nbrs M.μ κ) = wholeStep nbrs q.model.μ (q.liftCallback κ)) ∧
    (q.Descends → q.CallbackDescends κ → q.CallbackDescends (wholeStep nbrs M.μ κ))) ∧
  (∃ κ : ℕ → (PUnit.{1} → Bool × Bool) → PUnit.{1} → Bool × Bool,
    scratchLumping.Descends ∧ ¬ scratchLumping.CallbackDescends κ ∧
    scratchLumping.CallbackDescends (wholeStep (fun c => [c]) scratchModel.μ κ))

/-- Block-model maps push forward block runs, and block lumpings yield unique quotient block runs. -/
abbrev Shadow4 : Prop :=
  ∀ {X K ι : Type} {M N : BlockModel K ι} {B : Type}
      (F : BlockMap M N) (q : BlockLumping M B) (e : ℕ → X ≃ K × ι),
    (∀ (x : X → M.A) (n : ℕ), blockRun e N.f (F.h ∘ x) n = F.h ∘ blockRun e M.f x n) ∧
    (q.Descends ↔ ∃ g : ℕ → K → (ι → B) → ι → B, ∀ t k b, q.h ∘ M.f t k b = g t k (q.h ∘ b)) ∧
    (∀ {g : ℕ → K → (ι → B) → ι → B}, (∀ t k b, q.h ∘ M.f t k b = g t k (q.h ∘ b)) → g = q.model.f) ∧
    (q.Descends → ∀ (x : X → M.A) (n : ℕ),
      blockRun e q.model.f (q.h ∘ x) n = q.h ∘ blockRun e M.f x n)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro s1 s2 s3 s4
  exact ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Quotients.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨?_, ?_, ⟨?_, wholeStep_strictly_more⟩, ?_⟩
  · intro X M N B q
    exact ⟨q.descends_iff_exists_rule, fun h => q.rule_unique h,
      fun q' hh hd => q.rule_eq_of_section q' hh hd,
      fun hd F hF => ⟨q.lift_comp hd F hF, fun G hG => q.lift_unique hd F hF G hG⟩⟩
  · intro X nbrs M B q κ
    exact ⟨q.callbackDescends_iff_exists, fun h => q.callback_unique h,
      fun hd hκ x n => ⟨q.runWith_quotient hd hκ x n, q.erased_run hd hκ x n⟩⟩
  · intro X nbrs M B q κ
    exact ⟨fun hG x n => q.runWith_wholeStep_quotient hG x n,
      fun h => q.wholeStep_unique h,
      fun hκ => q.liftCallback_wholeStep hκ,
      fun hd hκ => q.wholeStep_descends hd hκ⟩
  · intro X K ι M N B F q e
    exact ⟨fun x n => F.blockRun_map e x n, q.descends_iff_exists_rule,
      fun h => q.rule_unique h, fun hd x n => q.blockRun_quotient hd e x n⟩

end CategoricalCellularAutomataProofs.Shadows.QuotientsAndBlockLumping
