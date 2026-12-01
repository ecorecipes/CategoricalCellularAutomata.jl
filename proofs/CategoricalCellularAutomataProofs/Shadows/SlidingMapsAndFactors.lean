import CategoricalCellularAutomataProofs.Sliding

/-!
# SA-PASS shadow module: Sliding maps, stochastic voter walls, CA factors, and sliding lumpings

Claim `cca.sliding-factors`, from `Sliding.lean`. Separates four atomic results:
1. Sliding maps preserve runs, embed cellwise maps faithfully, and strictly extend them (`kinkMap126_not_cellwise`).
2. Stochastic voter boundaries obey `wallsMap` and cannot be determined from a single cell's coin (`walls_need_other_coins`).
3. Surjective factorisation existence, uniqueness, and CA closure over finite groups (`factor_exists_iff`, `factor_unique`, `factor_isCA`).
4. Sliding lumpings have local quotient steps, preserve consistent runs, are unique on descending models, and strictly exceed global descent (`pairLumping`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.SlidingMapsAndFactors

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  ((∀ {X : Type} {nbrs : X → List X} {M N : CAModel X}
      (f : SlidingMap nbrs M N) (x : X → M.A) (n : ℕ),
      run nbrs N.μ (f.Φ x) n = f.Φ (run nbrs M.μ x n)) ∧
   (∀ {X : Type} [Nonempty X] {nbrs : X → List X} {M N : CAModel X} {f g : ModelMap M N},
      (ModelMap.toSliding f : SlidingMap nbrs M N) = ModelMap.toSliding g → f = g) ∧
   (∀ {n : ℕ} [Fact (1 < n)],
      ¬ ∃ h : Bool → Bool, ∀ (x : ZMod n → Bool) c, (kinkMap126 (n := n)).Φ x c = h (x c))) ∧
  ((∀ (n : ℕ) (coin : ℕ → ZMod n → Bool) (x : ZMod n → Bool) (t : ℕ),
      run (ringNbrs n) (ringModel n (wallRule coin)).μ (kink x) t =
        kink (run (ringNbrs n) (ringModel n (voterRule coin)).μ x t)) ∧
   (∀ {n : ℕ} [Fact (3 < n)],
      ¬ ∃ r : ZMod n → Bool → Bool → Bool → Bool → Bool,
        ∀ (coin : ℕ → ZMod n → Bool) (x : ZMod n → Bool) (c : ZMod n),
          kink (step (ringNbrs n) ((ringModel n (voterRule coin)).μ 0) x) c =
            r c (coin 0 c) (kink x (c - 1)) (kink x c) (kink x (c + 1)))) ∧
  ((∀ {S T : Type} {Φ : S → T}, Function.Surjective Φ → ∀ (F : S → S),
      (∃ F' : T → T, ∀ x, F' (Φ x) = Φ (F x)) ↔ ∀ x y, Φ x = Φ y → Φ (F x) = Φ (F y)) ∧
   (∀ {S T : Type} {Φ : S → T}, Function.Surjective Φ → ∀ {F : S → S} {F₁ F₂ : T → T},
      (∀ x, F₁ (Φ x) = Φ (F x)) → (∀ x, F₂ (Φ x) = Φ (F x)) → F₁ = F₂) ∧
   (∀ {G A B : Type} [Group G] [Finite G] {Φ : Config G A → Config G B},
      IsCA G Φ → Function.Surjective Φ → ∀ {F : Config G A → Config G A},
      IsCA G F → ∀ {F' : Config G B → Config G B},
      (∀ x, F' (Φ x) = Φ (F x)) → IsCA G F')) ∧
  ((∀ {X : Type} {M : CAModel X} {B : Type} (q : SlidingLumping M B) (nbrs : X → List X),
      (∀ t, ∃ w : X → List X, ∀ c y y', (∀ d ∈ w c, y d = y' d) → q.stepQ nbrs t y c = q.stepQ nbrs t y' c) ∧
      (∀ (x : X → M.A) (n : ℕ), (∀ k < n, q.Consistent (run nbrs M.μ x k)) →
        iterateStep (q.stepQ nbrs) (q.h ∘ x) n = q.h ∘ run nbrs M.μ x n) ∧
      (q.Descends nbrs → ∀ t x, q.stepQ nbrs t (q.h ∘ x) = q.h ∘ step nbrs (M.μ t) x) ∧
      (∀ {G : ℕ → (X → B) → X → B},
        (∀ t x, G t (q.h ∘ x) = q.h ∘ step nbrs (M.μ t) x) → G = q.stepQ nbrs)) ∧
   (∀ {n : ℕ} {x : ZMod n → (pairModel n).A},
      (pairLumping.Consistent x ↔ ∀ c, (x c).2 = (x (c + 1)).1) ∧
      (pairLumping.Consistent x → ∀ k,
        iterateStep (pairLumping.stepQ (ringNbrs n)) (pairLumping.h ∘ x) k =
          pairLumping.h ∘ run (ringNbrs n) (pairModel n).μ x k) ∧
      ¬ pairLumping.Descends (ringNbrs n)))

/-- Sliding maps preserve runs, contain cellwise maps faithfully, and strictly extend them (`kinkMap126`). -/
abbrev Shadow1 : Prop :=
  (∀ {X : Type} {nbrs : X → List X} {M N : CAModel X}
      (f : SlidingMap nbrs M N) (x : X → M.A) (n : ℕ),
    run nbrs N.μ (f.Φ x) n = f.Φ (run nbrs M.μ x n)) ∧
  (∀ {X : Type} [Nonempty X] {nbrs : X → List X} {M N : CAModel X} {f g : ModelMap M N},
    (ModelMap.toSliding f : SlidingMap nbrs M N) = ModelMap.toSliding g → f = g) ∧
  (∀ {n : ℕ} [Fact (1 < n)],
    ¬ ∃ h : Bool → Bool, ∀ (x : ZMod n → Bool) c, (kinkMap126 (n := n)).Φ x c = h (x c))

/-- Stochastic voter walls evolve via `wallRule` on adjacent coins and cannot use only one cell's coin. -/
abbrev Shadow2 : Prop :=
  (∀ (n : ℕ) (coin : ℕ → ZMod n → Bool) (x : ZMod n → Bool) (t : ℕ),
    run (ringNbrs n) (ringModel n (wallRule coin)).μ (kink x) t =
      kink (run (ringNbrs n) (ringModel n (voterRule coin)).μ x t)) ∧
  (∀ {n : ℕ} [Fact (3 < n)],
    ¬ ∃ r : ZMod n → Bool → Bool → Bool → Bool → Bool,
      ∀ (coin : ℕ → ZMod n → Bool) (x : ZMod n → Bool) (c : ZMod n),
        kink (step (ringNbrs n) ((ringModel n (voterRule coin)).μ 0) x) c =
          r c (coin 0 c) (kink x (c - 1)) (kink x c) (kink x (c + 1)))

/-- Surjective factorisation exists iff fibres are respected, is unique, and preserves `IsCA` on finite groups. -/
abbrev Shadow3 : Prop :=
  (∀ {S T : Type} {Φ : S → T}, Function.Surjective Φ → ∀ (F : S → S),
    (∃ F' : T → T, ∀ x, F' (Φ x) = Φ (F x)) ↔ ∀ x y, Φ x = Φ y → Φ (F x) = Φ (F y)) ∧
  (∀ {S T : Type} {Φ : S → T}, Function.Surjective Φ → ∀ {F : S → S} {F₁ F₂ : T → T},
    (∀ x, F₁ (Φ x) = Φ (F x)) → (∀ x, F₂ (Φ x) = Φ (F x)) → F₁ = F₂) ∧
  (∀ {G A B : Type} [Group G] [Finite G] {Φ : Config G A → Config G B},
    IsCA G Φ → Function.Surjective Φ → ∀ {F : Config G A → Config G A},
    IsCA G F → ∀ {F' : Config G B → Config G B},
    (∀ x, F' (Φ x) = Φ (F x)) → IsCA G F')

/-- Sliding lumpings are local, track consistent runs, are unique when descending, and strictly extend global descent. -/
abbrev Shadow4 : Prop :=
  (∀ {X : Type} {M : CAModel X} {B : Type} (q : SlidingLumping M B) (nbrs : X → List X),
    (∀ t, ∃ w : X → List X, ∀ c y y', (∀ d ∈ w c, y d = y' d) → q.stepQ nbrs t y c = q.stepQ nbrs t y' c) ∧
    (∀ (x : X → M.A) (n : ℕ), (∀ k < n, q.Consistent (run nbrs M.μ x k)) →
      iterateStep (q.stepQ nbrs) (q.h ∘ x) n = q.h ∘ run nbrs M.μ x n) ∧
    (q.Descends nbrs → ∀ t x, q.stepQ nbrs t (q.h ∘ x) = q.h ∘ step nbrs (M.μ t) x) ∧
    (∀ {G : ℕ → (X → B) → X → B},
      (∀ t x, G t (q.h ∘ x) = q.h ∘ step nbrs (M.μ t) x) → G = q.stepQ nbrs)) ∧
  (∀ {n : ℕ} {x : ZMod n → (pairModel n).A},
    (pairLumping.Consistent x ↔ ∀ c, (x c).2 = (x (c + 1)).1) ∧
    (pairLumping.Consistent x → ∀ k,
      iterateStep (pairLumping.stepQ (ringNbrs n)) (pairLumping.h ∘ x) k =
        pairLumping.h ∘ run (ringNbrs n) (pairModel n).μ x k) ∧
    ¬ pairLumping.Descends (ringNbrs n))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate := by
  intro s1 s2 s3 s4
  exact ⟨s1, s2, s3, s4⟩

/-- SA-PASS anchor: `Sliding.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨⟨fun f x n => f.run_map x n, fun e => ModelMap.toSliding_injective e,
      fun {_} _ => kinkMap126_not_cellwise⟩,
    ⟨fun n coin x t => (wallsMap (n := n) coin).run_map x t,
      fun {_} _ => walls_need_other_coins⟩,
    ⟨fun hs F => factor_exists_iff hs F,
      by intro S T Φ hs F F₁ F₂ h1 h2; exact factor_unique hs h1 h2,
      by intro G A B _ _ Φ hΦ hs F hF F' h; exact factor_isCA hΦ hs hF h⟩,
    ⟨fun q nbrs => ⟨fun t => q.stepQ_reads nbrs t,
        fun x n hc => q.run_consistent nbrs x n hc,
        fun hd t x => q.stepQ_comm nbrs hd t x,
        fun h => q.stepQ_unique nbrs h⟩,
      fun {_} {_} => ⟨pairLumping_consistent_iff,
        fun h0 k => pairLumping_run h0 k,
        pairLumping_not_descends⟩⟩⟩

end CategoricalCellularAutomataProofs.Shadows.SlidingMapsAndFactors
