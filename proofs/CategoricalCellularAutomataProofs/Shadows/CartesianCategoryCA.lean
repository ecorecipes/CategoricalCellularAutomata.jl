import CategoricalCellularAutomataProofs.Category

/-!
# SA-PASS shadow module: The cartesian category CA(G) of cellular automata

Claim `cca.cartesian-category`, from `Category.lean`. Decomposes the cartesian category
structure on `CAObj G` into three atomic shadows:
1. Closure of `IsCA` under cellular automata, identity, composition, and shift-equivariance.
2. Binary product universal property for `prodObj X Y` (`fstHom`, `sndHom`, `pairHom`, uniqueness).
3. Terminal object universal property for the one-letter alphabet `unitObj`.
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.CartesianCategoryCA

open CategoryTheory Limits
open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  ((∀ {G A B I : Type} [Monoid G] [Finite I] (S : I → G) (μ : (I → A) → B), IsCA G (ca S μ)) ∧
   (∀ {G : Type} [Monoid G] (A : Type), IsCA G (id : Config G A → Config G A)) ∧
   (∀ {G A B C : Type} [Monoid G] {f : Config G A → Config G B} {g : Config G B → Config G C},
      IsCA G f → IsCA G g → IsCA G (g ∘ f)) ∧
   (∀ {G A B : Type} [Monoid G] {f : Config G A → Config G B},
      IsCA G f → ∀ (g : G) (x : Config G A), f (shift g x) = shift g (f x))) ∧
  (∀ {G : Type} [Monoid G] (X Y : CAObj G),
    Nonempty (IsLimit (BinaryFan.mk (fstHom X Y) (sndHom X Y))) ∧
    ∀ {W : CAObj G} (f : W ⟶ X) (g : W ⟶ Y),
      (pairHom f g ≫ fstHom X Y = f) ∧
      (pairHom f g ≫ sndHom X Y = g) ∧
      ∀ (m : W ⟶ prodObj X Y),
        m ≫ fstHom X Y = f → m ≫ sndHom X Y = g → m = pairHom f g) ∧
  (∀ {G : Type} [Monoid G],
    Nonempty (IsTerminal (unitObj : CAObj G)) ∧
    ∀ (X : CAObj G), Nonempty (X ⟶ (unitObj : CAObj G)) ∧
      ∀ (m₁ m₂ : X ⟶ (unitObj : CAObj G)), m₁ = m₂)

/-- `IsCA` is closed under explicit rules, identity, and composition, and implies shift-equivariance. -/
abbrev Shadow1 : Prop :=
  (∀ {G A B I : Type} [Monoid G] [Finite I] (S : I → G) (μ : (I → A) → B), IsCA G (ca S μ)) ∧
  (∀ {G : Type} [Monoid G] (A : Type), IsCA G (id : Config G A → Config G A)) ∧
  (∀ {G A B C : Type} [Monoid G] {f : Config G A → Config G B} {g : Config G B → Config G C},
    IsCA G f → IsCA G g → IsCA G (g ∘ f)) ∧
  (∀ {G A B : Type} [Monoid G] {f : Config G A → Config G B},
    IsCA G f → ∀ (g : G) (x : Config G A), f (shift g x) = shift g (f x))

/-- Binary products `(A × B)^G` exist in `CAObj G` with universal pairing `pairHom`. -/
abbrev Shadow2 : Prop :=
  ∀ {G : Type} [Monoid G] (X Y : CAObj G),
    Nonempty (IsLimit (BinaryFan.mk (fstHom X Y) (sndHom X Y))) ∧
    ∀ {W : CAObj G} (f : W ⟶ X) (g : W ⟶ Y),
      (pairHom f g ≫ fstHom X Y = f) ∧
      (pairHom f g ≫ sndHom X Y = g) ∧
      ∀ (m : W ⟶ prodObj X Y),
        m ≫ fstHom X Y = f → m ≫ sndHom X Y = g → m = pairHom f g

/-- The one-letter alphabet `unitObj` is terminal in `CAObj G`. -/
abbrev Shadow3 : Prop :=
  ∀ {G : Type} [Monoid G],
    Nonempty (IsTerminal (unitObj : CAObj G)) ∧
    ∀ (X : CAObj G), Nonempty (X ⟶ (unitObj : CAObj G)) ∧
      ∀ (m₁ m₂ : X ⟶ (unitObj : CAObj G)), m₁ = m₂

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  exact ⟨s1, s2, s3⟩

/-- SA-PASS anchor: `Category.lean` proves `Candidate`. -/
theorem anchor : Candidate := by
  refine ⟨⟨fun S μ => isCA_ca S μ, fun A => isCA_id A, fun hf hg => isCA_comp hf hg,
      fun hf g x => hf.shift_comm g x⟩, ?_, ?_⟩
  · intro G _ X Y
    refine ⟨⟨prodIsLimit X Y⟩, fun f g => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · ext x h; simp [pairHom]
    · ext x h; simp [pairHom]
    · intro m h1 h2
      ext x h
      have e₁ := congrFun (congrFun (congrArg Subtype.val h1) x) h
      have e₂ := congrFun (congrFun (congrArg Subtype.val h2) x) h
      simp only [CAObj.comp_val, Function.comp_apply, fstHom_apply, sndHom_apply] at e₁ e₂
      exact Prod.ext e₁ e₂
  · intro G _
    refine ⟨⟨unitIsTerminal⟩, fun X => ⟨⟨unitIsTerminal.from X⟩, fun m₁ m₂ => ?_⟩⟩
    exact (unitIsTerminal.hom_ext m₁ m₂)

end CategoricalCellularAutomataProofs.Shadows.CartesianCategoryCA
