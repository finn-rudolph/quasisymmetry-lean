module

public import QS.Proofs.AlgFastRowsUnique
import QS.Lib.CertDeriv
import Mathlib.Tactic.Ring

/-! Every term of z⁵M gains a weight in the difference. Terms
without an explicit z have at least two factors of the tilt. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert RowLift Symbols

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {n d : ℤ}
  {p : PressureData} {s : ℝ} {w : Frame p s F} {a : Triple F}
  {J : Set ℝ} {f g u v : F⸨X⸩}

def gain (r : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun t _ q =>
    (decide (0 < gap 5 t.2) || Nat.ble 2 (digit t.2 4)) && q) r

theorem m_gain : gain ParticularAlg.Rows.Mrow = true := by decide +kernel

private theorem diff_prod (hg : Bound b n 0 g)
    (hu : Bound b n 1 u) (hv : Bound b n 1 v)
    (hfg : Bound b n 2 (f-g)) (huv : Bound b n 2 (u-v)) :
    Bound b n 3 (f*u*u-g*v*v) := by
  rw [show f*u*u-g*v*v = (f-g)*u*u + (g*(u-v)*u + g*v*(u-v)) by ring]
  exact ((hfg.mul hu).mul hu).weaken (by decide) |>.add
    (((hg.mul huv).mul hu).add ((hg.mul hv).mul huv))

variable {y z : ℕ → F⸨X⸩} {j : ℕ → DualNumber F}

theorem transfer {r : CPoly} (hn : 0 ≤ n) (hf : fits 5 r = true) (hg : gain r = true)
    (hy : ∀ i, Compare b (n+1) 2 (y i) (z i) (j i)) (hx : Bound b n 1 (z 4)) :
    Bound b n 3 (norm 5 y r - norm 5 z r) := by
  have hh (m : ℕ) (hm : m < 256^39) :=
    Compare.monomial (by omega : 0 < n+1) (by decide : (0:ℤ) < 2) hm hy
  induction r with
  | nil => rw [norm,norm,sub_zero]; exact .zero
  | cons t r ih =>
    simp only [fits,gain,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,
      decide_eq_true_eq] at hf hg
    rw [norm,norm,add_sub_add_comm,← mul_sub,← mul_sub]
    refine Bound.add ?_ (ih hf.2 hg.2)
    have hz := Bound.monomial (F := F) (b := b) (n := n) hf.1.2
    have h := hz.mul₀ (Bound.int t.1)
    rw [← mul_assoc]
    rcases hg.1 with he|he
    · have hm := (hh _ hf.1.1).error
      rw [add_sub_cancel_right] at hm
      exact (h.mul hm).weaken (by omega)
    · have ha : digit t.2 4 ≠ 0 := by omega
      have hb : digit (t.2 - 256^4) 4 ≠ 0 := by
        simp only [digit_sub_unit ha,↓reduceIte]
        omega
      rw [mono_sub_unit y ha, mono_sub_unit z ha, mono_sub_unit y hb, mono_sub_unit z hb]
      have hm := hh (t.2 - 256^4 - 256^4) (lt_of_le_of_lt
        ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hf.1.1)
      have h₂ := hm.model
      have h₃ := hm.error
      have h₄ := (hy 4).error
      rw [add_sub_cancel_right] at h₂ h₃ h₄
      have hu : Bound b n 1 (y 4) := by
        simpa only [sub_add_cancel] using (h₄.weaken (by decide : (1:ℤ) ≤ 2)).add hx
      exact (h.mul (diff_prod h₂ hu hx h₃ h₄)).weaken (by omega)

theorem Model.m_bound (m : Model w a b 14 2) (hc : Chart p J s)
    (hs : Solves w a b 14 2) (hx : Bound b 14 1 a.X) :
    Bound b 14 3 (norm 5 (a.args w) ParticularAlg.Rows.Mrow) := by
  have he := m.unique hc (by decide) hs
  have hp := m.probe (by decide : (0:ℤ) < 14+1) (by decide)
    (by rw [add_sub_cancel_right]; exact he)
  have ht := transfer (by decide : (0:ℤ) ≤ 14) fitsM m_gain hp.args hx
  rw [m_zero w hc,zero_sub] at ht
  simpa only [neg_neg] using ht.neg

end

end QS.ParticularAlg.Fast.Rows
