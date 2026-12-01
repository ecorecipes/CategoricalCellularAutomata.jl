import CategoricalCellularAutomataProofs.Models

/-!
# Quotients of models, with and without callbacks

A lumping of a model `M` is a map of cell states `h : M.A → B` with a section `s`
(`h (s b) = b`): a way to forget something, and a way to fill it back in. The package's
`quotient(model, h, section)` builds the quotient model from `M`'s own rule: lift the
neighbours with `s`, apply the rule, and map the result down with `h`.

That rule exists for every lumping. It makes `h` a map of models exactly when the next state,
mapped by `h`, does not depend on what `h` forgets (`Lumping.Descends`), and then it is the only
rule that does, whichever section was used (`Lumping.rule_unique`), and the quotient has the
universal property of a quotient: every map of models that does not distinguish what `h` forgets
factors through it, uniquely (`Lumping.lift_comp`, `Lumping.lift_unique`).

A callback acts on the whole configuration, not cell by cell, and runs after each step. It
lifts in the same way, `y ↦ h ∘ κ (s ∘ y)`, under the same kind of condition
(`Lumping.CallbackDescends`). With both conditions the quotient, with its lifted callback, runs
every run of the original mapped by `h` (`Lumping.runWith_quotient`). The package's
`pushforward(f, prob; callback=:lift)` is this construction.

Mapping down between the rule and the callback loses whatever lives only inside a step: a layer
the rule writes, the callback reads, and the next rule overwrites. The rule and the callback can
instead be treated as one step, `wholeStep`. The same construction applies to it: lift the
configuration, take the step, map down. `Lumping.wholeStep_descends` and
`Lumping.liftCallback_wholeStep` show this extends the separate construction, and
`wholeStep_strictly_more` shows the extension is strict. The package's
`pushforward(f, prob; callback=:lift_step)` is this construction.

Block rules, whose cells are written a block at a time, get the same construction one level up
(`BlockLumping`). Together with `Lumping` this covers every rule `quotient` accepts.

The last theorem of `Lumping` says what erasing a layer after every step can show. If `h` forgets without
feedback, the erased run agrees with the original on everything kept (`Lumping.erased_run`). So a
difference between the two disproves the map; agreement on one problem does not prove it.
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs

open CategoryTheory

universe u

variable {X : Type u} {nbrs : X → List X}

/-- The run of a time-dependent rule with a callback: each step applies the rule, then the
callback `κ n` to the whole configuration. -/
def runWith {A : Type u} (nbrs : X → List X) (μ : ℕ → X → List A → A)
    (κ : ℕ → (X → A) → X → A) (x : X → A) : ℕ → X → A
  | 0 => x
  | n + 1 => κ n (step nbrs (μ n) (runWith nbrs μ κ x n))

/-- A map of models that commutes with two callbacks sends runs with the first to runs with the
second. -/
theorem ModelMap.runWith_map {M N : CAModel X} (F : ModelMap M N)
    (κM : ℕ → (X → M.A) → X → M.A) (κN : ℕ → (X → N.A) → X → N.A)
    (hκ : ∀ n x, F.h ∘ κM n x = κN n (F.h ∘ x)) (x : X → M.A) (n : ℕ) :
    runWith nbrs N.μ κN (F.h ∘ x) n = F.h ∘ runWith nbrs M.μ κM x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runWith, ih, ModelMap.step_map, hκ]

/-- One step with its callback, as a single map of configurations. -/
def wholeStep {A : Type u} (nbrs : X → List X) (μ : ℕ → X → List A → A)
    (κ : ℕ → (X → A) → X → A) (n : ℕ) (x : X → A) : X → A :=
  κ n (step nbrs (μ n) x)

/-- The run of any time-dependent map of configurations. -/
def iterateStep {A : Type u} (G : ℕ → (X → A) → X → A) (x : X → A) : ℕ → X → A
  | 0 => x
  | n + 1 => G n (iterateStep G x n)

/-- A run with a callback is the run of its whole steps. -/
theorem runWith_eq_iterateStep {A : Type u} (μ : ℕ → X → List A → A)
    (κ : ℕ → (X → A) → X → A) (x : X → A) (n : ℕ) :
    runWith nbrs μ κ x n = iterateStep (wholeStep nbrs μ κ) x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runWith, iterateStep, wholeStep, ih]

/-- A way to forget something about cell states of `M`, and to fill it back in. -/
structure Lumping (M : CAModel X) (B : Type u) where
  /-- the map of cell states -/
  h : M.A → B
  /-- the lift of a cell state -/
  s : B → M.A
  /-- lifting and mapping down changes nothing -/
  h_s : ∀ b, h (s b) = b

namespace Lumping

variable {M N : CAModel X} {B : Type u} (q : Lumping M B)

theorem h_comp_s : q.h ∘ q.s = _root_.id := funext q.h_s

theorem map_h_map_s (l : List B) : (l.map q.s).map q.h = l := by
  rw [List.map_map, q.h_comp_s, List.map_id]

/-- The quotient model: lift the neighbours, apply `M`'s rule, map the result down. -/
def model : CAModel X where
  A := B
  μ t c l := q.h (M.μ t c (l.map q.s))

/-- The next state, mapped by `h`, does not depend on what `h` forgets. -/
def Descends : Prop :=
  ∀ t c (l l' : List M.A), l.map q.h = l'.map q.h → q.h (M.μ t c l) = q.h (M.μ t c l')

/-- When the dynamics do not depend on what is forgotten, `h` is a map onto the quotient. -/
def map (hd : q.Descends) : ModelMap M q.model where
  h := q.h
  comm t c l := hd t c l ((l.map q.h).map q.s) (q.map_h_map_s _).symm

/-- **Any rule that `h` commutes with is the quotient's**, whichever section was used. -/
theorem rule_unique {μ' : ℕ → X → List B → B}
    (comm : ∀ t c l, q.h (M.μ t c l) = μ' t c (l.map q.h)) : μ' = q.model.μ := by
  funext t c l
  show μ' t c l = q.h (M.μ t c (l.map q.s))
  rw [comm, q.map_h_map_s]

/-- **`h` commutes with some rule exactly when the dynamics do not depend on what it forgets.**
This is what `is_model_map` tests for a quotient. -/
theorem descends_iff_exists_rule :
    q.Descends ↔ ∃ μ' : ℕ → X → List B → B, ∀ t c l, q.h (M.μ t c l) = μ' t c (l.map q.h) := by
  constructor
  · intro hd
    exact ⟨q.model.μ, (q.map hd).comm⟩
  · rintro ⟨μ', comm⟩ t c l l' e
    rw [comm, comm, e]

/-- Two sections of the same map give the same quotient rule. -/
theorem rule_eq_of_section (q' : Lumping M B) (hh : q'.h = q.h) (hd : q.Descends) :
    q'.model.μ = q.model.μ := by
  apply q.rule_unique
  intro t c l
  have e : l.map q.h = ((l.map q.h).map q'.s).map q.h := by
    have := q'.map_h_map_s (l.map q.h)
    rw [hh] at this
    exact this.symm
  show q.h (M.μ t c l) = q'.h (M.μ t c ((l.map q.h).map q'.s))
  rw [hh]
  exact hd t c _ _ e

/-- The map out of the quotient induced by a map of models that does not distinguish what `h`
forgets. -/
def lift (F : ModelMap M N) (hF : ∀ a a', q.h a = q.h a' → F.h a = F.h a') :
    ModelMap q.model N where
  h b := F.h (q.s b)
  comm t c l := by
    show F.h (q.s (q.h (M.μ t c (l.map q.s)))) = N.μ t c (l.map fun b => F.h (q.s b))
    rw [hF _ _ (q.h_s _), F.comm, List.map_map]
    rfl

/-- **Universal property, existence.** The map factors through the quotient. -/
theorem lift_comp (hd : q.Descends) (F : ModelMap M N)
    (hF : ∀ a a', q.h a = q.h a' → F.h a = F.h a') :
    (q.map hd).comp (q.lift F hF) = F := by
  apply ModelMap.ext
  funext a
  exact hF _ _ (q.h_s _)

/-- **Universal property, uniqueness.** The factorisation is the only one. -/
theorem lift_unique (hd : q.Descends) (F : ModelMap M N)
    (hF : ∀ a a', q.h a = q.h a' → F.h a = F.h a') (G : ModelMap q.model N)
    (hG : (q.map hd).comp G = F) : G = q.lift F hF := by
  apply ModelMap.ext
  funext b
  have e : F.h (q.s b) = G.h (q.h (q.s b)) := by rw [← hG]; rfl
  show G.h b = F.h (q.s b)
  rw [e, q.h_s]

/-- The callback of the quotient: lift the configuration, apply the callback, map down. -/
def liftCallback (κ : ℕ → (X → M.A) → X → M.A) : ℕ → (X → B) → X → B :=
  fun n y => q.h ∘ κ n (q.s ∘ y)

/-- What a callback leaves, mapped by `h`, does not depend on what `h` forgets. -/
def CallbackDescends (κ : ℕ → (X → M.A) → X → M.A) : Prop :=
  ∀ n (x x' : X → M.A), q.h ∘ x = q.h ∘ x' → q.h ∘ κ n x = q.h ∘ κ n x'

theorem h_comp_s_comp (y : X → B) : q.h ∘ (q.s ∘ y) = y := by
  funext c
  exact q.h_s (y c)

/-- When the callback does not depend on what is forgotten, `h` commutes with the lifted
callback. -/
theorem liftCallback_comm {κ : ℕ → (X → M.A) → X → M.A} (hκ : q.CallbackDescends κ) (n : ℕ)
    (x : X → M.A) : q.h ∘ κ n x = q.liftCallback κ n (q.h ∘ x) :=
  hκ n x (q.s ∘ (q.h ∘ x)) (q.h_comp_s_comp (q.h ∘ x)).symm

/-- **`h` commutes with some callback exactly when the callback does not depend on what it
forgets.** -/
theorem callbackDescends_iff_exists {κ : ℕ → (X → M.A) → X → M.A} :
    q.CallbackDescends κ ↔
      ∃ κ' : ℕ → (X → B) → X → B, ∀ n x, q.h ∘ κ n x = κ' n (q.h ∘ x) := by
  constructor
  · intro hκ
    exact ⟨q.liftCallback κ, q.liftCallback_comm hκ⟩
  · rintro ⟨κ', comm⟩ n x x' e
    rw [comm, comm, e]

/-- **Any callback that `h` commutes with is the lifted one.** -/
theorem callback_unique {κ : ℕ → (X → M.A) → X → M.A} {κ' : ℕ → (X → B) → X → B}
    (comm : ∀ n x, q.h ∘ κ n x = κ' n (q.h ∘ x)) : κ' = q.liftCallback κ := by
  funext n y
  show κ' n y = q.h ∘ κ n (q.s ∘ y)
  rw [comm, q.h_comp_s_comp]

/-- **The quotient with its lifted callback runs every run of the original, mapped by `h`.** -/
theorem runWith_quotient (hd : q.Descends) {κ : ℕ → (X → M.A) → X → M.A}
    (hκ : q.CallbackDescends κ) (x : X → M.A) (n : ℕ) :
    runWith nbrs q.model.μ (q.liftCallback κ) (q.h ∘ x) n = q.h ∘ runWith nbrs M.μ κ x n :=
  (q.map hd).runWith_map κ (q.liftCallback κ) (q.liftCallback_comm hκ) x n

/-- The quotient of any map of configurations that does not depend on what `h` forgets runs its
runs mapped by `h`. `liftCallback` and `CallbackDescends` do not use that `G` is a callback, so
what they say about callbacks, existence and uniqueness included, holds for whole steps. -/
theorem iterateStep_quotient {G : ℕ → (X → M.A) → X → M.A} (hG : q.CallbackDescends G)
    (x : X → M.A) (n : ℕ) :
    iterateStep (q.liftCallback G) (q.h ∘ x) n = q.h ∘ iterateStep G x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterateStep]
    rw [ih]
    exact (q.liftCallback_comm hG n _).symm

/-- **Treating the rule and the callback as one step, the quotient runs every run of the original,
mapped by `h`**, when what a whole step leaves does not depend on what `h` forgets. Neither the
rule nor the callback need satisfy that alone. -/
theorem runWith_wholeStep_quotient {κ : ℕ → (X → M.A) → X → M.A}
    (hG : q.CallbackDescends (wholeStep nbrs M.μ κ)) (x : X → M.A) (n : ℕ) :
    iterateStep (q.liftCallback (wholeStep nbrs M.μ κ)) (q.h ∘ x) n =
      q.h ∘ runWith nbrs M.μ κ x n := by
  rw [runWith_eq_iterateStep]
  exact q.iterateStep_quotient hG x n

/-- **Any whole step that `h` commutes with is the lifted one.** -/
theorem wholeStep_unique {κ : ℕ → (X → M.A) → X → M.A} {G' : ℕ → (X → B) → X → B}
    (comm : ∀ n x, q.h ∘ wholeStep nbrs M.μ κ n x = G' n (q.h ∘ x)) :
    G' = q.liftCallback (wholeStep nbrs M.μ κ) :=
  q.callback_unique comm

/-- The original's step from a lifted configuration, mapped down, is the quotient's step. -/
theorem h_step_lift (t : ℕ) (y : X → B) :
    q.h ∘ step nbrs (M.μ t) (q.s ∘ y) = step nbrs (q.model.μ t) y := by
  funext c
  simp only [Function.comp_apply, step, Lumping.model, List.map_map]

/-- **When the callback does not depend on what `h` forgets, lifting the whole step is the separate
construction**: the quotient's rule, then the lifted callback. No condition on the rule is needed:
the quotient's rule is defined by lifting. -/
theorem liftCallback_wholeStep {κ : ℕ → (X → M.A) → X → M.A} (hκ : q.CallbackDescends κ) :
    q.liftCallback (wholeStep nbrs M.μ κ) = wholeStep nbrs q.model.μ (q.liftCallback κ) := by
  funext n y
  show q.h ∘ κ n (step nbrs (M.μ n) (q.s ∘ y)) =
    q.h ∘ κ n (q.s ∘ step nbrs (q.model.μ n) y)
  apply hκ
  rw [q.h_comp_s_comp, q.h_step_lift]
  rfl

/-- One step from configurations that `h` does not distinguish gives results it does not
distinguish, when the rule does not depend on what it forgets. -/
theorem step_congr (hd : q.Descends) (t : ℕ) {x y : X → M.A} (e : q.h ∘ x = q.h ∘ y) :
    q.h ∘ step nbrs (M.μ t) x = q.h ∘ step nbrs (M.μ t) y := by
  funext c
  refine hd t c _ _ ?_
  simp only [List.map_map, e]

/-- **What erasing shows.** Run with what `h` forgets filled back in by the section after every
step: if neither the rule nor the callback depends on it, everything `h` keeps agrees with the
original run. So a difference disproves the map; agreement on one problem does not prove it. -/
theorem erased_run (hd : q.Descends) {κ : ℕ → (X → M.A) → X → M.A}
    (hκ : q.CallbackDescends κ) (x : X → M.A) (n : ℕ) :
    q.h ∘ runWith nbrs M.μ (fun n y => q.s ∘ (q.h ∘ κ n y)) (q.s ∘ (q.h ∘ x)) n =
      q.h ∘ runWith nbrs M.μ κ x n := by
  induction n with
  | zero => exact q.h_comp_s_comp (q.h ∘ x)
  | succ n ih =>
    simp only [runWith]
    rw [q.h_comp_s_comp]
    exact hκ n _ _ (q.step_congr hd n ih)

/-- **What holds of the rule and the callback separately holds of the whole step.** -/
theorem wholeStep_descends (hd : q.Descends) {κ : ℕ → (X → M.A) → X → M.A}
    (hκ : q.CallbackDescends κ) : q.CallbackDescends (wholeStep nbrs M.μ κ) :=
  fun n _ _ e => hκ n _ _ (q.step_congr hd n e)

end Lumping

/-- A model on one cell with a kept layer and a scratch layer: its rule copies the kept layer to
the scratch layer. -/
def scratchModel : CAModel PUnit.{1} where
  A := Bool × Bool
  μ _ _ l := match l with
    | [a] => (a.1, a.1)
    | _ => (false, false)

/-- Forgetting the scratch layer. -/
def scratchLumping : Lumping scratchModel Bool where
  h := Prod.fst
  s b := (b, false)
  h_s _ := rfl

/-- **The whole step strictly extends the separate construction.** A rule writes a layer that it
does not read, and a callback reads it in the same step. The rule lets `h` forget that layer and the
whole step does too, but the callback does not, so by `Lumping.callbackDescends_iff_exists` no
callback of the smaller state commutes with it. -/
theorem wholeStep_strictly_more :
    ∃ κ : ℕ → (PUnit.{1} → Bool × Bool) → PUnit.{1} → Bool × Bool,
      scratchLumping.Descends ∧ ¬ scratchLumping.CallbackDescends κ ∧
        scratchLumping.CallbackDescends (wholeStep (fun c => [c]) scratchModel.μ κ) := by
  refine ⟨fun _ x c => ((x c).2, (x c).2), ?_, ?_, ?_⟩
  · intro t c l l' e
    cases l with
    | nil =>
      cases l' with
      | nil => rfl
      | cons _ _ => simp at e
    | cons a l =>
      cases l' with
      | nil => simp at e
      | cons a' l' =>
        simp only [List.map_cons, List.cons.injEq] at e
        cases l with
        | nil =>
          cases l' with
          | nil => exact e.1
          | cons _ _ => simp at e
        | cons _ _ =>
          cases l' with
          | nil => simp at e
          | cons _ _ => rfl
  · intro hκ
    have := congrFun
      (hκ 0 (fun _ => (true, true)) (fun _ => (true, false)) rfl) PUnit.unit
    simp [scratchLumping] at this
  · intro n x x' e
    funext c
    exact congrFun e c

/-! ## Block rules

A block rule does not fit `μ t c : List A → A`: a Margolus step cuts the cells into blocks, and
each block's cells are written together. Here the cells are cut by an equivalence `X ≃ K × ι`
(block `k`, position `i` within it), which may change from step to step, as the Margolus offsets
do. The same construction applies one level up, with a block of states in place of a list. -/

/-- A block model: cell states and, at each time and for each block, a map of block states. -/
structure BlockModel (K ι : Type u) where
  /-- the cell states -/
  A : Type u
  /-- the new states of block `k` at time `t` from its states -/
  f : ℕ → K → (ι → A) → ι → A

variable {K ι : Type u}

/-- One step of a block rule: each cell takes its place in the new states of its block. -/
def blockStep {A : Type u} (e : X ≃ K × ι) (f : K → (ι → A) → ι → A) (x : X → A) : X → A :=
  fun c => f (e c).1 (fun j => x (e.symm ((e c).1, j))) (e c).2

/-- The run of a block rule, with the partition of step `t` given by `e t`. -/
def blockRun {A : Type u} (e : ℕ → X ≃ K × ι) (f : ℕ → K → (ι → A) → ι → A) (x : X → A) :
    ℕ → X → A
  | 0 => x
  | n + 1 => blockStep (e n) (f n) (blockRun e f x n)

/-- A map of block models: a map of cell states commuting with the block rules. -/
@[ext]
structure BlockMap (M N : BlockModel K ι) where
  /-- the map of cell states, applied cell by cell -/
  h : M.A → N.A
  /-- the new states of a block, mapped, are the new states from the mapped block -/
  comm : ∀ t k b, h ∘ M.f t k b = N.f t k (h ∘ b)

/-- **Maps of block models send runs to runs.** -/
theorem BlockMap.blockRun_map {M N : BlockModel K ι} (F : BlockMap M N)
    (e : ℕ → X ≃ K × ι) (x : X → M.A) (n : ℕ) :
    blockRun e N.f (F.h ∘ x) n = F.h ∘ blockRun e M.f x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext c
    simp only [blockRun, ih, blockStep, Function.comp_apply]
    exact (congrFun (F.comm n (e n c).1 _) (e n c).2).symm

/-- A way to forget something about cell states of a block model, and to fill it back in. -/
structure BlockLumping (M : BlockModel K ι) (B : Type u) where
  /-- the map of cell states -/
  h : M.A → B
  /-- the lift of a cell state -/
  s : B → M.A
  /-- lifting and mapping down changes nothing -/
  h_s : ∀ b, h (s b) = b

namespace BlockLumping

variable {M : BlockModel K ι} {B : Type u} (q : BlockLumping M B)

theorem h_comp_s_comp (y : ι → B) : q.h ∘ (q.s ∘ y) = y := by
  funext i
  exact q.h_s (y i)

/-- The quotient block model: lift the block, apply `M`'s rule, map the result down. -/
def model : BlockModel K ι where
  A := B
  f t k b := q.h ∘ M.f t k (q.s ∘ b)

/-- The new states of a block, mapped by `h`, do not depend on what `h` forgets. -/
def Descends : Prop :=
  ∀ t k (b b' : ι → M.A), q.h ∘ b = q.h ∘ b' → q.h ∘ M.f t k b = q.h ∘ M.f t k b'

/-- When the dynamics do not depend on what is forgotten, `h` is a map onto the quotient. -/
def map (hd : q.Descends) : BlockMap M q.model where
  h := q.h
  comm t k b := hd t k b (q.s ∘ (q.h ∘ b)) (q.h_comp_s_comp (q.h ∘ b)).symm

/-- **Any block rule that `h` commutes with is the quotient's**, whichever section was used. -/
theorem rule_unique {g : ℕ → K → (ι → B) → ι → B}
    (comm : ∀ t k b, q.h ∘ M.f t k b = g t k (q.h ∘ b)) : g = q.model.f := by
  funext t k b
  show g t k b = q.h ∘ M.f t k (q.s ∘ b)
  rw [comm, q.h_comp_s_comp]

/-- **`h` commutes with some block rule exactly when the dynamics do not depend on what it
forgets.** -/
theorem descends_iff_exists_rule :
    q.Descends ↔ ∃ g : ℕ → K → (ι → B) → ι → B, ∀ t k b, q.h ∘ M.f t k b = g t k (q.h ∘ b) := by
  constructor
  · intro hd
    exact ⟨q.model.f, (q.map hd).comm⟩
  · rintro ⟨g, comm⟩ t k b b' e
    rw [comm, comm, e]

/-- **The quotient runs every run of the original, mapped by `h`.** -/
theorem blockRun_quotient (hd : q.Descends) (e : ℕ → X ≃ K × ι) (x : X → M.A) (n : ℕ) :
    blockRun e q.model.f (q.h ∘ x) n = q.h ∘ blockRun e M.f x n :=
  (q.map hd).blockRun_map e x n

end BlockLumping

end CategoricalCellularAutomataProofs
