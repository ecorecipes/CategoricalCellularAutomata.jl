import CategoricalCellularAutomataProofs.Linear

/-!
# SA-PASS shadow module: Linear cellular automata and the monoid algebra representation

Claim `cca.linear-ca`, from `Linear.lean`. Separates:
1. Composition via convolution and identification with multiplication in `MonoidAlgebra R G`.
2. Unit and iteration powers in `MonoidAlgebra R G` (`linCA_one`, `linCA_pow`).
3. Every linear cellular automaton satisfies `IsCA G` (`isCA_linCA`).
-/

set_option autoImplicit false

namespace CategoricalCellularAutomataProofs.Shadows.LinearCAAndMonoidAlgebra

open CategoricalCellularAutomataProofs

abbrev Candidate : Prop :=
  ((∀ {G R : Type} [Monoid G] [CommSemiring R] (a b : G →₀ R) (x : Config G R),
      linCA b (linCA a x) = linCA (conv a b) x) ∧
   (∀ {G R : Type} [Monoid G] [CommSemiring R] (a b : MonoidAlgebra R G),
      (a * b : MonoidAlgebra R G) = (conv a b : G →₀ R)) ∧
   (∀ {G R : Type} [Monoid G] [CommSemiring R] (a b : MonoidAlgebra R G) (x : Config G R),
      linCA b (linCA a x) = linCA (a * b : MonoidAlgebra R G) x)) ∧
  ((∀ {G R : Type} [Monoid G] [CommSemiring R] (x : Config G R),
      linCA (1 : MonoidAlgebra R G) x = x) ∧
   (∀ {G R : Type} [Monoid G] [CommSemiring R] (a : MonoidAlgebra R G) (n : ℕ) (x : Config G R),
      (linCA a)^[n] x = linCA (a ^ n : MonoidAlgebra R G) x)) ∧
  (∀ {G R : Type} [Monoid G] [CommSemiring R] (a : G →₀ R), IsCA G (linCA a))

/-- Convolution realizes composition of linear CAs and coincides with `MonoidAlgebra` multiplication. -/
abbrev Shadow1 : Prop :=
  (∀ {G R : Type} [Monoid G] [CommSemiring R] (a b : G →₀ R) (x : G → R),
    linCA b (linCA a x) = linCA (conv a b) x) ∧
  (∀ {G R : Type} [Monoid G] [CommSemiring R] (a b : MonoidAlgebra R G),
    (a * b : MonoidAlgebra R G) = (conv a b : G →₀ R))

/-- The algebra unit acts as the identity and `n`-fold iteration matches `a ^ n`. -/
abbrev Shadow2 : Prop :=
  (∀ {G R : Type} [Monoid G] [CommSemiring R] (x : G → R),
    linCA (1 : MonoidAlgebra R G) x = x) ∧
  (∀ {G R : Type} [Monoid G] [CommSemiring R] (a : MonoidAlgebra R G) (n : ℕ) (x : G → R),
    (linCA a)^[n] x = linCA (a ^ n : MonoidAlgebra R G) x)

/-- Every finitely supported linear automaton is a cellular automaton (`IsCA G`). -/
abbrev Shadow3 : Prop :=
  ∀ {G R : Type} [Monoid G] [CommSemiring R] (a : G →₀ R), IsCA G (linCA a)

theorem forward1 : Candidate → Shadow1 := fun hc => ⟨hc.1.1, hc.1.2.1⟩
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate := by
  intro s1 s2 s3
  refine ⟨⟨s1.1, s1.2, ?_⟩, s2, s3⟩
  intro G R _ _ a b x
  rw [s1.1 a b x, s1.2 a b]

/-- SA-PASS anchor: `Linear.lean` proves `Candidate`. -/
theorem anchor : Candidate :=
  ⟨⟨fun a b x => linCA_conv a b x,
    fun a b => monoidAlgebra_mul_eq_conv a b,
    fun a b x => linCA_mul a b x⟩,
   ⟨fun x => linCA_one x, fun a n x => linCA_pow a n x⟩,
   fun a => isCA_linCA a⟩

end CategoricalCellularAutomataProofs.Shadows.LinearCAAndMonoidAlgebra
