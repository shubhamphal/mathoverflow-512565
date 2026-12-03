module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Mathoverflow512565

open Filter

/-- A group `G` satisfies a set of group laws `laws` if every word in `laws` evaluates to `1`
under every assignment of its variables in `G`. -/
def Satisfies (laws : Set (FreeGroup ℕ)) (G : Type) [Group G] : Prop :=
  ∀ w ∈ laws, ∀ values : ℕ → G, FreeGroup.lift values w = 1

/-- A group `G` is universal up to size `n` in the variety defined by `laws` if `G` satisfies
`laws` and embeds every finite group satisfying `laws` of cardinality at most `n`. -/
def UniversalUpTo (laws : Set (FreeGroup ℕ)) (n : ℕ) (G : Type) [Group G] : Prop :=
  Satisfies laws G ∧
    ∀ (H : Type) [Group H] [Finite H], Satisfies laws H → Nat.card H ≤ n →
      ∃ f : H →* G, Function.Injective f

/-- The set of cardinalities of finite groups that are universal up to size `n` in the variety
defined by `laws`. -/
def admissibleSizes (laws : Set (FreeGroup ℕ)) (n : ℕ) : Set ℕ :=
  {k | ∃ (G : Type) (group : Group G),
    Finite G ∧ Nat.card G = k ∧ @UniversalUpTo laws n G group}

/-- For every set of group laws `laws` and every size bound `n`, there is a least cardinality
of a finite group in the variety of `laws` that embeds all finite groups in the variety of
cardinality at most `n`. -/
theorem exists_least_admissibleSize (laws : Set (FreeGroup ℕ)) (n : ℕ) :
    ∃ k, IsLeast (admissibleSizes laws n) k := by
  sorry

/-- There exists a group variety of bounded exponent dividing `36000` whose least finite
`n`-universal group size `f(n)` satisfies `2 ^ (n ^ 3) <= f(n)` for all sufficiently large `n`
and `(n! : Real) ^ d / (f(n) : Real) -> 0` as `n -> infty` for every `d : Nat`. -/
theorem exists_bounded_exponent_variety_superexponential :
    ∃ (laws : Set (FreeGroup ℕ)) (f : ℕ → ℕ),
      FreeGroup.of 0 ^ 36000 ∈ laws ∧
      (∀ n, IsLeast (admissibleSizes laws n) (f n)) ∧
      (∀ᶠ n in atTop, 2 ^ (n ^ 3) ≤ f n) ∧
      ∀ d : ℕ, Tendsto (fun n => (n.factorial : ℝ) ^ d / (f n : ℝ)) atTop (nhds 0) := by
  sorry

/-- Affirmative answer to MathOverflow 512565 (Noah Schweber, June 2026): there exists a
variety of groups whose least finite `n`-universal group size `f(n)` satisfies
`n! / f(n) -> 0` as `n -> infty`. -/
theorem mathoverflow_512565 :
    ∃ (laws : Set (FreeGroup ℕ)) (f : ℕ → ℕ),
      (∀ n, IsLeast (admissibleSizes laws n) (f n)) ∧
      Tendsto (fun n => (n.factorial : ℝ) / (f n : ℝ)) atTop (nhds 0) := by
  sorry

end Mathoverflow512565

end
