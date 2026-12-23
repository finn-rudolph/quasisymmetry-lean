module

public import QS.Proofs.PlaceSpinLiftExpansion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Selection of the actual next scale. None of the three errors
needs to be nonzero. The integral step is always included. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y t : F} {h : Curve F k} {a b c d : ℂ} {r : ℚ} {m : ℕ}

noncomputable section

structure Step (v : Valuation F ℤᵐ⁰) (z f : F) (m : ℕ) (r : ℚ) (d : ℂ) : Prop where
  place : IsPlace v
  nz : z ≠ 0
  sz : v z < 1
  nf : f ≠ 0
  sf : v f < v (z ^ m)
  limit : HasLimit v (z ^ (m+1) / f) d
  ratio : r = ord v f / ord v z

theorem choose (h : Curve F k) (hv : IsPlace v) (nz : z ≠ 0) (sz : v z < 1)
    (hx : v x < v (z ^ m)) (hy : v y < v (z ^ m)) (ht : v t < v (z ^ m)) :
    ∃ (f : F) (r : ℚ) (d a b c : ℂ), Step v z f m r d ∧
      HasLimit v (x / f) a ∧ HasLimit v (y / f) b ∧ HasLimit v (t / f) c ∧
      ((d = 1 ∧ f = z ^ (m+1) ∧ r = m+1) ∨
       d = 0 ∧ (m : ℚ) < r ∧ r < m+1 ∧ ¬(a = 0 ∧ b = 0 ∧ c = 0)) := by
  let Z := z ^ (m+1)
  have nZ := pow_ne_zero (m+1) nz
  have pZ : 0 < v Z := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nZ)
  have pz := (ord_pos nz).mpr sz
  have sZ : v Z < v (z ^ m) := by
    rw [show Z = z ^ m * z from pow_succ _ _, map_mul]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) sz
  have reg {a b : F} (hb : 0 < v b) (ha : v a ≤ v b) : v (a/b) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ hb).mpr ha
  by_cases hh : max (v x) (max (v y) (v t)) ≤ v Z
  · obtain ⟨hl, hm, hn⟩ := (show _ ∧ _ ∧ _ from
      (and_congr_right (fun _ => max_le_iff)).mp (max_le_iff.mp hh))
    obtain ⟨a, ha⟩ := h.residue hv (reg pZ hl)
    obtain ⟨b, hb⟩ := h.residue hv (reg pZ hm)
    obtain ⟨c, hc⟩ := h.residue hv (reg pZ hn)
    refine ⟨Z, m+1, 1, a,b,c, ⟨hv,nz,sz,nZ,sZ,?_,?_⟩,ha,hb,hc,.inl ⟨rfl,rfl,rfl⟩⟩
    · change HasLimit v (Z / Z) 1
      rw [div_self nZ]; simp [HasLimit]
    · unfold Z
      rw [(ord_isOrder v).pow nz, mul_div_cancel_right₀ _ pz.ne']; push_cast; rfl
  have hr := lt_of_not_ge hh
  obtain ⟨f, hf⟩ : ∃ f : F, v f = max (v x) (max (v y) (v t)) := by
    rcases max_choice (v x) (max (v y) (v t)) with g | g
    · exact ⟨x,g.symm⟩
    rw [g]
    rcases max_choice (v y) (v t) with g | g
    · exact ⟨y,g.symm⟩
    exact ⟨t,g.symm⟩
  rw [← hf] at hr
  have sf := hf.trans_lt (max_lt hx (max_lt hy ht))
  have pf := pZ.trans hr
  have nf := v.ne_zero_iff.mp pf.ne'
  obtain ⟨a, ha⟩ := h.residue hv (reg pf (hf.ge.trans' (le_max_left _ _)))
  obtain ⟨b, hb⟩ := h.residue hv (reg pf (hf.ge.trans' (le_max_of_le_right (le_max_left _ _))))
  obtain ⟨c, hc⟩ := h.residue hv (reg pf (hf.ge.trans' (le_max_of_le_right (le_max_right _ _))))
  refine ⟨f, _, 0,a,b,c, ⟨hv,nz,sz,nf,sf,limit_zero.mpr ?_,rfl⟩,ha,hb,hc,
    .inr ⟨rfl,?_,?_,?_⟩⟩
  · rw [map_div₀]; exact (div_lt_one₀ pf).mpr hr
  · rw [lt_div_iff₀ pz, ← (ord_isOrder v).pow nz, ord_lt (pow_ne_zero _ nz) nf]
    exact sf
  · rw [div_lt_iff₀ pz, ← Nat.cast_one, ← Nat.cast_add, ← (ord_isOrder v).pow nz, ord_lt nf nZ]
    exact hr
  · rintro ⟨rfl,rfl,rfl⟩
    have lt {a : F} (ha : HasLimit v (a/f) 0) : v a < v f := by
      rw [limit_zero, map_div₀, div_lt_one₀ pf] at ha
      exact ha
    exact lt_irrefl _ (hf.trans_lt (max_lt (lt ha) (max_lt (lt hb) (lt hc))))

namespace Step

variable (l : Step v z f m r d)

theorem fp (l : Step v z f m r d) : 0 < v f :=
  pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.nf)

theorem zs (l : Step v z f m r d) : v (z ^ (m+1)) ≤ v f := by
  have he := l.limit.reg l.place
  rwa [map_div₀, div_le_one₀ l.fp] at he

theorem st (l : Step v z f m r d) : v f < 1 :=
  l.sf.trans_le (reg_pow l.sz.le _)

theorem ef (l : Step v z f m r d) (h : Curve F k) :
    v (E h z f - algebraMap ℂ F (r : ℂ) * f) < v f := by
  rw [← err l.nf, l.ratio, Rat.cast_div, E, div_right_comm]
  exact (h.euler l.place l.nz ((ord_pos l.nz).mpr l.sz).ne' l.nf).2

theorem ez (l : Step v z f m r d) (h : Curve F k) : E h z z = z := by
  have hn := (h.euler l.place l.nz ((ord_pos l.nz).mpr l.sz).ne' l.nz).1
  rw [E, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hn]

theorem one (l : Step v z f 0 r d) (h : Curve F k) : Frame h v z 0 0 f 0 0 r := by
  refine ⟨l.place,l.nz,l.sz,l.nf,l.st,by simp,by simp,.inl rfl,.inl rfl,.inl rfl,
    ?_,?_,?_,?_,?_,l.ef h⟩ <;> simp [E,h.diff_zero,l.fp]

theorem two (l : Step v z f 1 r d) (h : Curve F k) : Frame h v z z 0 f d 0 r := by
  refine ⟨l.place,l.nz,l.sz,l.nf,l.st,l.sz,by simp,.inr (by simpa using l.sf),
    .inr (by rw [map_zero]; exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.nz)),.inl rfl,?_,?_,?_,l.ez h,?_,l.ef h⟩
  · simpa [sq] using (err l.nf).mp l.limit
  all_goals simp [E,h.diff_zero,l.fp]

theorem three (l : Step v z f 2 r d) (h : Curve F k) : Frame h v z z (z^2) f 0 d r := by
  have sz : v (z ^ 2) < v z := by
    rw [sq,map_mul]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.nz)) l.sz
  refine ⟨l.place,l.nz,l.sz,l.nf,l.st,l.sz,sq_zero l.sz,.inr (l.sf.trans sz),.inr sz,
    .inr l.sf,?_,?_,?_,l.ez h,?_,l.ef h⟩
  · simp [sq,l.fp]
  · rw [show z*z^2 = z^(2+1) by ring]
    exact (err l.nf).mp l.limit
  · rw [show z^2*z^2 = z^(2+1)*z by ring, map_mul]
    exact (mul_le_mul_left l.zs _).trans_lt (mul_lt_of_lt_one_right l.fp l.sz)
  · rw [sq, E_mul, l.ez h]; ring

end Step

end
end QS.PressurePlace.LiftJet
