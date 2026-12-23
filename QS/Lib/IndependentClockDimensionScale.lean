module

public import QS.Lib.IndependentClockDimensionCompact
public import QS.Lib.IndependentClockDimensionDisk

/-! Common factor for the first correction. In a differential disk the
factor can be chosen among the four generators of the normal ideal. -/

public section

namespace QS.IndependentClock.Disk

open MomentField Direction

variable {K L : Type*} [Field K] [Algebra ℝ K] [Field L] {o : K → ℚ}
  {F : IntermediateField ℝ K} {D : Derivation ℤ K K} (p : Disk F D o)

theorem divides {a b : p.ring} (hn : a ≠ 0) (ho : OrdGe o b.val (o a.val)) : a ∣ b := by
  have ha : a.val ≠ 0 := fun he => hn (Subtype.ext he)
  have hb := p.order.ge_div ho ha
  rw [sub_self] at hb
  exact ⟨⟨_,F.div_mem (p.ring_mem b) (p.ring_mem a),hb⟩,Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

theorem common {a : p.ring} (hn : a ≠ 0) (b : p.ring) :
    ∃ r : p.ring, r ≠ 0 ∧ r ∣ a ∧ r ∣ b ∧ (r = a ∨ r = b) := by
  by_cases h : OrdGe o b.val (o a.val)
  · exact ⟨a,hn,dvd_refl _,p.divides hn h,Or.inl rfl⟩
  obtain ⟨hb,ho⟩ := not_or.mp h
  have hb' : b ≠ 0 := fun he => hb (congrArg Subtype.val he)
  exact ⟨b,hb',p.divides hb' (Or.inr (le_of_not_ge ho)),dvd_refl _,Or.inr rfl⟩

theorem scale (t b a l e : p.ring) (he : e ≠ 0) :
    ∃ r μ A B C E : p.ring, Compact.Scale p.deriv t b a l e r μ A B C E ∧
      (A = 1 ∨ B = 1 ∨ C = 1 ∨ E = 1) := by
  obtain ⟨x,hx,hxe,hxa,hx'⟩ := p.common he a
  obtain ⟨y,hy,hyx,hyl,hy'⟩ := p.common hx l
  obtain ⟨r,hr,hry,hrc,hr'⟩ := p.common hy (angle t b)
  obtain ⟨A,hA⟩ := hry.trans (hyx.trans hxa)
  obtain ⟨B,hB⟩ := hry.trans hyl
  obtain ⟨C,hC⟩ := hrc
  obtain ⟨E,hE⟩ := hry.trans (hyx.trans hxe)
  have hr₀ : r.val ≠ 0 := fun he => hr (Subtype.ext he)
  obtain ⟨μ,hμ⟩ := p.divides (b := p.deriv r) hr (p.bound _ (p.ring_mem r) hr₀)
  refine ⟨r,μ,A,B,C,E,⟨hr,hμ,hA,hB,hC,hE⟩,?_⟩
  have hh {u z : p.ring} (hu : u = r*z) (h : r = u) : z = 1 :=
    mul_left_cancel₀ hr (by rw [← hu,mul_one,h])
  rcases hr' with rfl | h
  · rcases hy' with rfl | h
    · rcases hx' with h | h
      · exact Or.inr (Or.inr (Or.inr (hh hE h)))
      · exact Or.inl (hh hA h)
    · exact Or.inr (Or.inl (hh hB h))
  exact Or.inr (Or.inr (Or.inl (hh hC h)))

theorem obstruct [CharZero L] {π : p.ring →+* L} {δ : Derivation ℤ L L}
    {t b a l e x n i : p.ring} (he : e ≠ 0) (h : Compact p.deriv e t a b l x n i)
    (f : Fiber p.deriv δ π e t n) (hh : ∃ o, AtPole.Horizon δ o) : False := by
  obtain ⟨r,μ,A,B,C,E,s,hs⟩ := p.scale t b a l e he
  apply h.impossible f s hh
  rcases hs with h | h | h | h <;> simp [h]

end QS.IndependentClock.Disk
