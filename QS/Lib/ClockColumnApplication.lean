module

public import QS.Lib.ClockColumnShort
public import QS.Lib.ClockColumnFull

/-! The two clock columns on a specified chart. For the first pair
the equation with no oscillator source uses the very same chart,
including its inclusion of ℂ and all the profile data. -/

public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support Corner

variable {M : Type} [Field M] [CharZero M] {u : Site} {f : u.Fibre} {p : f.Watch}
  {a : p.Pair M} {c : Chart a} {ep : u.EndPoint} {A B : ℂ}

omit [CharZero M] in
private theorem speed_full (a : p.Pair M) (h : ep.speed = 1) :
    (point a ep).R = 1 := by change incl a ep.speed = 1;rw [h,map_one]

private theorem speed_thirds (a : p.Pair M) (h : ep.speed = 2/3) (t : ep.spin^2 = -1) :
    (point a ep).R = 2/3 ∧ (point a ep).T^2 = -1 := by
  change incl a ep.speed = 2/3 ∧ incl a ep.spin^2 = -1
  rw [h,map_div₀,map_ofNat,map_ofNat,← map_pow,t,map_neg,map_one]
  exact ⟨rfl,rfl⟩

omit [CharZero M] in
private theorem speed_last (a : p.Pair M) (h : ep.speed = 7/16) (t : ep.spin^2 = 1/32) :
    (point a ep).R = 7/16 ∧ (point a ep).T^2 = 1/32 := by
  change incl a ep.speed = 7/16 ∧ incl a ep.spin^2 = 1/32
  rw [h,map_div₀,map_ofNat,map_ofNat,← map_pow,t,map_div₀,map_one,map_ofNat]
  exact ⟨rfl,rfl⟩

-- Reduce the actual polar slots and the three projected responses over the same field.
set_option maxHeartbeats 600000 in
theorem first_test (g : Given c ep) (pol : u.Polar ep.rev 1 A B) :
    FirstTest ep.speed ep.spin (u.d₀-3*orientation ep.rev*u.B₁₁) := by
  obtain ⟨P,Q,hp,hq⟩ := second_modes c
  have he := f.first_pair c.φ (g.place.1 ▸ pol : u.Polar f.r 1 A B)
  rw [Support.base c A,Support.base c B] at he
  have h : Modes c (incl a A) (incl a B) P Q := ⟨he.1,he.2,hp,hq⟩
  have hl := h.logs g .first (by intro h;cases h)
  have hn : amp a .first (incl a A) P ≠ 0 := (map_ne_zero_iff _ (incl a).injective).mpr pol.pos
  have ht (h₀ : ep.spin = 0) : (point a ep).T = 0 := by
    change incl a ep.spin = 0
    rw [h₀,map_zero]
  constructor
  · intro hs hg
    apply hl.zero_first hn (ht ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hg)) true
    change incl a ep.speed = 1/2
    rw [hs,map_div₀,map_one,map_ofNat]
  · intro hs hg
    obtain ⟨hr,hv⟩ := speed_thirds a hs hg
    exact ⟨M,‹Field M›,‹CharZero M›,incl a,hl.thirdsFirst hn hr hv⟩
  · intro hs hg
    obtain ⟨hr,hv⟩ := speed_last a hs hg
    exact ⟨M,‹Field M›,‹CharZero M›,incl a,hl.lastFirst hn hr hv⟩
  · intro hs hg
    exact hl.zero_first hn (ht hg) false (speed_full a hs)
  intro hs _
  have hr := speed_full a hs
  have h₀ := h.logs g .free (fun _ => hr)
  have hv : amp a .free (incl a A) P ≠ 0 :=
    (map_ne_zero_iff _ (incl a).injective).mpr (inv_ne_zero u.N_ne)
  have hr' : incl a (u.d₀-3*orientation ep.rev*u.B₁₁) = (point a ep).r := by
    rw [g.place.1,map_sub,map_mul,map_mul,map_ofNat]
    change _ = incl a u.d₀ - 3*incl a (orientation f.r*u.B₁₁)
    rw [map_mul,mul_assoc]
  refine ⟨M,‹Field M›,‹CharZero M›,incl a,(point a ep).freeM,hl.full hn hr,?_⟩
  rw [hr']
  exact h₀.full hv hr

-- Compare all three second-pair tests against the lifted chart slots.
set_option maxHeartbeats 600000 in
/-- At Z³t even an active first pair does not contribute. The absence
hypothesis is needed later for the square comparison. -/
theorem second_test (g : Given c ep) (pol : u.Polar ep.rev 2 A B) :
    SecondTest ep.speed ep.spin := by
  obtain ⟨L,R,hl,hr⟩ := first_modes c
  have he := f.second_pair c.φ (g.place.1 ▸ pol : u.Polar f.r 2 A B)
  rw [Support.base c A,Support.base c B] at he
  have h : Modes c L R (incl a A) (incl a B) := ⟨hl,hr,he.1,he.2⟩
  have hh := h.logs g .second (by intro h;cases h)
  have hn : amp a .second L (incl a A) ≠ 0 := (map_ne_zero_iff _ (incl a).injective).mpr pol.pos
  constructor
  · intro hs hg
    obtain ⟨hs',hg'⟩ := speed_thirds a hs hg
    exact ⟨M,‹Field M›,‹CharZero M›,incl a,hh.thirdsSecond hn hs' hg'⟩
  · intro hs hg
    obtain ⟨hs',hg'⟩ := speed_last a hs hg
    exact ⟨M,‹Field M›,‹CharZero M›,incl a,hh.lastSecond hn hs' hg'⟩
  intro hs _
  exact ⟨M,‹Field M›,‹CharZero M›,incl a,hh.full hn (speed_full a hs)⟩

end QS.ClockExclusion.Column
