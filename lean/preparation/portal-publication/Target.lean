import Mathlib

def wishpool_target_prop : Prop :=
  let Triple := List ℕ × List ℕ × List ℕ
  let collectParts (t : Triple) : List ℕ :=
    t.1 ++ t.2.1 ++ t.2.2
  let descending (xs : List ℕ) : Prop :=
    xs.Pairwise (fun a b => b ≤ a)
  let boundedPartition (m s : ℕ) (xs : List ℕ) : Prop :=
    xs.length = m ∧ descending xs ∧ ∀ a ∈ xs, 0 < a ∧ a ≤ s
  let fixedWeightTriples (n p firstBound secondBound thirdBound w : ℕ) : Type :=
    {t : Triple //
      boundedPartition n firstBound t.1 ∧
      boundedPartition p secondBound t.2.1 ∧
      boundedPartition (n + p) thirdBound t.2.2 ∧
      (collectParts t).sum = w}
  let precedes (source image : Triple) : Prop :=
    ∃ sourceSorted imageSorted : List ℕ,
      List.Perm (collectParts source) sourceSorted ∧
      List.Perm (collectParts image) imageSorted ∧
      descending sourceSorted ∧ descending imageSorted ∧
      ∀ k : ℕ, 1 ≤ k → (sourceSorted.take k).sum ≤ (imageSorted.take k).sum
  ∀ n p j w : ℕ,
    0 < n → 0 < p → 0 < j →
    2 * (n + p) ≤ w → w ≤ n * p + (2 * j + 1) * (n + p) →
    ∃ f : fixedWeightTriples n p (p + j) j (j + 1) w →
        fixedWeightTriples n p (p + j + 1) (j + 1) j w,
      Function.Bijective f ∧ ∀ t, precedes t.val (f t).val
