module

public import QS.Lib.CertProducts
public import QS.Lib.CertLayout
import QS.Lib.CertSum

/-! One step of a polynomial conversion as a checked sum of products.
The layout lemmas (`liftP`, `below`, `eval_liftP`, `eval_below`) are in `QS.Lib.CertLayout`.

A `Step` is `N · raw + c · ∏ fs · out + ∑ h · z = 0` modulo the unit pairs. If `raw` and every `z`
vanish at a point and `c` and the factors `fs` do not, then `out` vanishes there (`Step.sound`);
`Step.sound_below` reads `raw` at a point in the layout of the raw input. -/

@[expose] public section

namespace QS.Products

open QS.Cert

/-- `N · raw + c · ∏ fs · out + ∑_{(h, z) ∈ rest} h · z`. -/
structure Step where
  N : CPoly
  raw : CPoly
  c : CPoly
  fs : List CPoly
  out : CPoly
  rest : List (CPoly × CPoly)

/-- The products of a step. -/
def Step.ts (s : Step) : List (List CPoly) :=
  [s.N, s.raw] :: (s.c :: (s.fs ++ [s.out])) :: s.rest.map fun p => [p.1, p.2]

/-- **A step.** At values with `y 0 · y 1 = 1` and `y 2 · y 3 = 1`: if `raw` and every second
entry of `rest` vanish, and `c` and every factor in `fs` do not, then `out` vanishes. -/
theorem Step.sound (s : Step) (y : ℕ → ℝ) (hc : checkProducts s.ts [] = true)
    (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1) (hraw : eval y s.raw = 0)
    (hrest : ∀ p ∈ s.rest, eval y p.2 = 0) (hc0 : eval y s.c ≠ 0) (hfs : ∀ f ∈ s.fs, eval y f ≠ 0) :
    eval y s.out = 0 := by
  have h := checkProducts_sound y _ _ hc h01 h23
  have hr : ((s.rest.map fun p => [p.1, p.2]).map fun t => (t.map (eval y)).prod).sum = 0 := by
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    simp [hrest p hp]
  unfold Step.ts at h
  simp only [List.map_cons, List.sum_cons, List.prod_cons, List.map_nil, List.prod_nil, List.map_append,
    List.prod_append] at h
  rw [hr, eval_nil] at h
  simp only [hraw, mul_one, mul_zero, zero_add, add_zero] at h
  have hp : (s.fs.map (eval y)).prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff]
    intro h0
    obtain ⟨f, hf, hf0⟩ := List.mem_map.1 h0
    exact hfs f hf hf0
  rcases mul_eq_zero.1 h with h1 | h1
  · exact absurd h1 hc0
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hp
    · exact h2

/-- `Step.sound` with `raw` read at a point `x` that agrees with `y` on the `n` variables of `raw`: the
conversion from the layout of the raw input to that of the certificate. -/
theorem Step.sound_below (s : Step) (x y : ℕ → ℝ) (n : ℕ) (hc : checkProducts s.ts [] = true)
    (hb : below n s.raw = true) (hxy : ∀ i < n, x i = y i) (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1)
    (hraw : eval x s.raw = 0) (hrest : ∀ p ∈ s.rest, eval y p.2 = 0) (hc0 : eval y s.c ≠ 0)
    (hfs : ∀ f ∈ s.fs, eval y f ≠ 0) : eval y s.out = 0 :=
  s.sound y hc h01 h23 (by rw [← eval_below x y n _ hb hxy]; exact hraw) hrest hc0 hfs

end QS.Products
