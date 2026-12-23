module

public import QS.Proofs.AlgFastRowsRead
import QS.Lib.CertSum

/-! The input map common to both comparisons. The four early
oscillators are zero by the particular hypothesis. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {J : Set ℝ} {w : Frame p s F} {a : Triple F} {b : Budget F} {c : Cut}
  {y : ℕ → F} {f : F⸨X⸩}

def slots (x v₀ u : Packed) (jp jt : ℕ → Packed) (index : ℕ → ℕ := id) : ℕ → Packed
  | 0 | 1 => raw []
  | 2 => v 6
  | 4 => x
  | 5 => plus x v₀
  | 6 => jp 1
  | 7 => jp 2
  | 8 => jp 3
  | 9 => jp 4
  | 10 => jp 5
  | 12 => u
  | 13 => jt 1
  | 14 => jt 2
  | 15 => jt 3
  | 16 => jt 4
  | 17 => jt 5
  | 19 | 20 | 21 | 22 | 23 | 24 => raw []
  | 3 => v 3
  | 11 => v 11
  | 18 => v 18
  | j => v (index j)

theorem variable_rep {i : ℕ} {z : ℂ} (hi : i ≠ 0) (he : y i = algebraMap ℂ F z) :
    Rep c b y (v i) (algebraMap ℂ F⸨X⸩ z) := by
  apply Rep.exactVal _ (Bound.scalar _)
  rw [constant_map,← he]
  simpa [atZ,hi] using var (atZ y) i

theorem bound_jet {n : ℤ} (hs : Stable b w.L) (hv : Bound b n 0 a.V)
    (hf : Bound b n 0 f) (k : ℕ) : Bound b n 0 (a.jet w.L f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact hv.mul₀ (ih.factor hs _)

structure Profiles (p : PressureData) (s : ℝ) (y : ℕ → F) (index : ℕ → ℕ := id) : Prop where
  freq : y 6 = algebraMap ℂ F (constants p s 2)
  inv : y 3 = algebraMap ℂ F (constants p s 3)
  p6 : y 11 = algebraMap ℂ F (constants p s 11)
  t6 : y 18 = algebraMap ℂ F (constants p s 18)
  rest : ∀ i, index (i+25) ≠ 0 ∧ y (index (i+25)) = algebraMap ℂ F (constants p s (i+25))

theorem assign (hc : Chart p J s) (hs : Stable b w.L) (hy : Values c b y)
    {index : ℕ → ℕ} (hp : Profiles p s y index) {x v₀ u : Packed} {jp jt : ℕ → Packed}
    (hx : Rep c b y x a.X) (hv : Rep c b y v₀ a.V) (hu : Rep c b y u a.U)
    (hbx : Bound b c.n 0 a.X) (hbv : Bound b c.n 0 a.V) (hbu : Bound b c.n 0 a.U)
    (hP : ∀ i, 1 ≤ i → i ≤ 5 → Rep c b y (jp i) (a.jet w.L (a.X+a.V) i))
    (hT : ∀ i, 1 ≤ i → i ≤ 5 → Rep c b y (jt i) (a.jet w.L a.U i)) :
    Assignment c b y (slots x v₀ u jp jt index) (a.args w) := by
  refine ⟨hy,?_,?_,?_,?_⟩
  · change (algebraMap ℂ F⸨X⸩ w.κ)^2 = _
    rw [← map_pow,w.sq,map_neg,map_ofNat]
  · exact map_inv₀ (algebraMap ℂ F⸨X⸩) w.κ
  · intro i
    have hbp := bound_jet hs hbv (hbx.add hbv)
    have hbt := bound_jet hs hbv hbu
    match i with
    | 0 | 1 | 2 | 3 | 11 | 18 | 19 | 20 | 21 | 22 | k+25 => exact .scalar _
    | 4 => exact hbx
    | 5 => exact hbx.add hbv
    | 6 => exact hbp 1
    | 7 => exact hbp 2
    | 8 => exact hbp 3
    | 9 => exact hbp 4
    | 10 => exact hbp 5
    | 12 => exact hbu
    | 13 => exact hbt 1
    | 14 => exact hbt 2
    | 15 => exact hbt 3
    | 16 => exact hbt 4
    | 17 => exact hbt 5
    | 23 | 24 => exact .zero
  · have hm := hc.particular 1 1 (by decide) ⟨by decide,by decide,rfl⟩ s hc.center
    have hn := hc.particular 2 2 (by decide) ⟨by decide,by decide,rfl⟩ s hc.center
    have hz {r : ℝ} (hr : r = 0) : Rep c b y (raw []) (algebraMap ℂ F⸨X⸩ (r:ℂ)) := by
      rw [hr,Complex.ofReal_zero,map_zero]
      exact Rep.zero _ _ _
    intro i hi
    match i with
    | 0 | 1 => omega
    | 2 => exact variable_rep (by decide) hp.freq
    | 3 => exact variable_rep (by decide) hp.inv
    | 4 => exact hx
    | 5 => exact hx.add hv
    | 6 => exact hP 1 (by decide) (by decide)
    | 7 => exact hP 2 (by decide) (by decide)
    | 8 => exact hP 3 (by decide) (by decide)
    | 9 => exact hP 4 (by decide) (by decide)
    | 10 => exact hP 5 (by decide) (by decide)
    | 11 => exact variable_rep (by decide) hp.p6
    | 12 => exact hu
    | 13 => exact hT 1 (by decide) (by decide)
    | 14 => exact hT 2 (by decide) (by decide)
    | 15 => exact hT 3 (by decide) (by decide)
    | 16 => exact hT 4 (by decide) (by decide)
    | 17 => exact hT 5 (by decide) (by decide)
    | 18 => exact variable_rep (by decide) hp.t6
    | 19 => exact hz hm.1
    | 20 => exact hz hm.2
    | 21 => exact hz hn.1
    | 22 => exact hz hn.2
    | 23 | 24 => exact Rep.zero _ _ _
    | k+25 => exact variable_rep (hp.rest k).1 (hp.rest k).2

end

end QS.ParticularAlg.Fast.Rows.Code
