module

public import QS.Proofs.SliceDriftBalance
public import QS.Proofs.SliceDriftEstimate
public import QS.Proofs.SliceDriftIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! `BinormalSliceRigidity`. Sufficient differential identities on a period of the
physical strength chart. I is an ideal of errors controlled by the size
of the five base functions, invariant under longitude differentiation. -/

@[expose] public section

namespace QS.SliceDrift

open Filter Set Topology

variable {A : Type*} [CommRing A]

/-- A ring of smooth functions, restricted to a time strip around the axis. -/
structure Strip (A : Type*) [CommRing A] extends Window A where
  U : Set ℝ
  pos : 0 < L
  op : IsOpen U
  mid : 0 ∈ U
  D : Diff A
  T : Diff A
  cont : ∀ a, ContinuousOn (fun p : ℝ × ℝ => ev p.1 p.2 a) (U ×ˢ univ)
  per : ∀ a t, t ∈ U → Function.Periodic (fun l => ev t l a) L
  time : ∀ a t, t ∈ U → ∀ l, HasDerivAt (fun x => ev x l a) (ev t l (T a)) t
  space : ∀ a t, t ∈ U → ∀ l, HasDerivAt (fun x => ev t x a) (ev t l (D a)) l

def sizeSq (H b u c d : A) : A := H^2 + b^2 + u^2 + c^2 + d^2

/-- The first-order slice system. The coefficient r will be s² + w⁻². -/
structure System (p : Strip A) where
  W : Wave A
  a : A
  D_eq : W.D = p.D
  M_eq : ∀ f, W.M f = p.T f + a * p.D f
  Da : p.D a = 0
  H : A
  b : A
  u : A
  h : A
  s : A
  r : A
  n : A
  wn : W.w * n = 1
  wpos : ∀ t ∈ p.U, ∀ l, 0 < p.ev t l W.w
  TH : p.T H = u
  I : Ideal A
  estimates : I ≤ p.small (sizeSq H b u (p.T b) (p.T u))
  stable : ∀ f ∈ I, p.D f ∈ I
  HH : H ∈ I
  Hb : b ∈ I
  Hu : u ∈ I
  Hc : p.T b ∈ I
  Hd : p.T u ∈ I
  errZ : W.errZ ∈ I
  errY : W.errY ∈ I
  errW : W.M W.w + 2*W.w*W.S ∈ I
  cubic : p.T h - 2*s*p.T (p.T b) + r*p.T (p.T u) +
    8*n*(W.z*W.R + W.y*W.S) ∈ I

namespace System

variable {p : Strip A} (k : System p)

def size : A := sizeSq k.H k.b k.u (p.T k.b) (p.T k.u)
def density : A := k.size + k.W.e
def flux : A := k.W.flux - k.a*k.W.e
def coeff (t : ℝ) : Three :=
  (p.ev t 0 (p.T k.h), p.ev t 0 (p.T (p.T k.b)), p.ev t 0 (p.T (p.T k.u)))

theorem size_le (t : ℝ) (ht : t ∈ p.U) (l : ℝ) :
    p.ev t l k.H ^ 2 ≤ p.ev t l k.size ∧ p.ev t l k.size ≤ p.ev t l k.density := by
  have hw := k.wpos t ht l
  simp only [density, size, sizeSq, Wave.e, map_add, map_mul, map_pow]
  exact ⟨by linarith only [sq_nonneg (p.ev t l k.b), sq_nonneg (p.ev t l k.u),
    sq_nonneg (p.ev t l (p.T k.b)), sq_nonneg (p.ev t l (p.T k.u))],
    le_add_of_nonneg_right (by positivity)⟩

theorem incl : k.I ≤ p.small k.density := by
  apply k.estimates.trans
  apply p.toWindow.small_mono
  filter_upwards [p.op.mem_nhds p.mid] with t ht l _
  exact (k.size_le t ht l).2

theorem wave_small : k.W.R ∈ p.small k.density ∧ k.W.S ∈ p.small k.density := by
  have hn : k.n*k.density ∈ p.quad k.density := by
    apply Ideal.mul_mem_left
    apply p.toWindow.self_mem_quad
    filter_upwards [p.op.mem_nhds p.mid] with t ht l _
    exact le_trans (sq_nonneg _) ((k.size_le t ht l).1.trans (k.size_le t ht l).2)
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L,
      p.ev t l k.W.R ^ 2 + p.ev t l k.W.S ^ 2 ≤ p.ev t l (k.n*k.density) := by
    filter_upwards [p.op.mem_nhds p.mid] with t ht l _
    have hw := k.wpos t ht l
    have he := congrArg (p.ev t l) k.wn
    rw [map_mul, map_one] at he
    have hn' : 0 ≤ p.ev t l k.n := nonneg_of_mul_nonneg_right (by rw [he]; norm_num) hw
    have hs : 0 ≤ p.ev t l k.size := le_trans (sq_nonneg _) (k.size_le t ht l).1
    rw [density, Wave.e, mul_add, ← mul_assoc, mul_comm k.n k.W.w, k.wn, one_mul]
    simp only [map_add, map_mul, map_pow]
    exact le_add_of_nonneg_left (mul_nonneg hn' hs)
  constructor
  · apply p.toWindow.small_of_mul hn
    filter_upwards [h] with t ht l hl
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (ht l hl)
  · apply p.toWindow.small_of_mul hn
    filter_upwards [h] with t ht l hl
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (ht l hl)

theorem test_small : p.T k.h - 2*k.s*p.T (p.T k.b) + k.r*p.T (p.T k.u) ∈
    p.small k.density := by
  obtain ⟨hR,hS⟩ := k.wave_small
  have h := k.incl k.cubic
  exact ((p.small k.density).add_mem_iff_left (Ideal.mul_mem_left _ (8*k.n)
    (add_mem (Ideal.mul_mem_left _ _ hR) (Ideal.mul_mem_left _ _ hS)))).mp h

theorem diff_eq : p.T k.W.e - p.D k.flux = k.W.M k.W.e - k.W.D k.W.flux := by
  rw [k.M_eq, k.D_eq, flux, map_sub, dmul, k.Da]
  ring

theorem loss : p.T k.density - p.D k.flux -
    (2*p.T k.b*p.T (p.T k.b) + 2*p.T k.u*p.T (p.T k.u)) ∈ p.quad k.density := by
  have hm := k.W.balance_mem k.incl (by rw [k.D_eq]; exact k.stable)
    k.errZ k.errY (((p.small k.density).add_mem_iff_left (Ideal.mul_mem_left _ (2*k.W.w) k.wave_small.2)).mp
      (k.incl k.errW)) k.wave_small.1 k.wave_small.2
  rw [← k.diff_eq] at hm
  have he : p.T k.density - p.D k.flux -
      (2*p.T k.b*p.T (p.T k.b) + 2*p.T k.u*p.T (p.T k.u)) =
      (p.T k.W.e - p.D k.flux) + 2*(k.H*k.u + k.b*p.T k.b + k.u*p.T k.u) := by
    simp only [density, size, sizeSq, map_add, dsq, k.TH]
    ring
  rw [he]
  apply p.toWindow.pairs
  exact add_mem hm (Ideal.mul_mem_left _ _ (add_mem (add_mem
    (Ideal.mul_mem_mul (k.incl k.HH) (k.incl k.Hu)) (Ideal.mul_mem_mul (k.incl k.Hb) (k.incl k.Hc)))
    (Ideal.mul_mem_mul (k.incl k.Hu) (k.incl k.Hd))))

theorem young {a b C f g : ℝ} {v : Three}
    (hg : |g - (2*a*v.2.1 + 2*b*v.2.2)| ≤ C * f)
    (hs : a^2 + b^2 ≤ f) : |g| ≤ (C+1)*f + 2*‖v‖^2 := by
  have h1 : v.2.1 ^ 2 ≤ ‖v‖^2 := by
    exact sq_le_sq.mpr (by
      rw [abs_norm, ← Real.norm_eq_abs]
      exact (norm_fst_le v.2).trans (norm_snd_le v))
  have h2 : v.2.2 ^ 2 ≤ ‖v‖^2 := sq_le_sq.mpr (by
    rw [abs_norm, ← Real.norm_eq_abs]
    exact (norm_snd_le v.2).trans (norm_snd_le v))
  rw [abs_le] at hg ⊢
  constructor
  · linarith only [h1,h2,hs,hg.1,sq_nonneg (a+v.2.1),sq_nonneg (b+v.2.2)]
  · linarith only [h1,h2,hs,hg.2,sq_nonneg (a-v.2.1),sq_nonneg (b-v.2.2)]

/-- Consequence for an actual strip. The three coefficients have no l
dependence. All initial information is taken at t = 0. -/
theorem vanish
    (hb : ∀ t ∈ p.U, ∀ l, p.ev t l (p.T k.h) = (k.coeff t).1 ∧
      p.ev t l (p.T (p.T k.b)) = (k.coeff t).2.1 ∧
      p.ev t l (p.T (p.T k.u)) = (k.coeff t).2.2)
    (hH : ∀ t ∈ p.U, ∀ l, p.ev t l k.H = p.ev t 0 k.H)
    (hinit : ∀ l, p.ev 0 l k.density = 0)
    (hind : ∀ a, (∀ l, row (fun t l => p.ev t l k.s) (fun t l => p.ev t l k.r) 0 a l = 0) →
      a = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p.ev t 0 k.H = 0 := by
  obtain ⟨B, _, hB⟩ := k.test_small
  obtain ⟨C, _, hC⟩ := k.loss
  refine propagate (f := fun t l => p.ev t l k.density) (g := fun t l => p.ev t l (p.T k.density))
    (j := fun t l => p.ev t l k.flux) (j' := fun t l => p.ev t l (p.D k.flux))
    (A := C+1) (B := B) (a := k.coeff) p.pos p.op p.mid
    (p.cont _) (p.cont _) (p.cont _) (p.cont _) (p.cont _) (p.time _) (p.space _)
    (fun t ht => by simpa using p.per k.flux t ht 0)
    (p.per _ _ p.mid) (p.per _ _ p.mid) hind hinit ?_
  filter_upwards [p.op.mem_nhds p.mid,hB,hC] with t ht hbt hct l hl
  obtain ⟨he,hb',hu'⟩ := hb t ht l
  obtain ⟨h1,h2⟩ := k.size_le t ht l
  rw [hH t ht l] at h1
  refine ⟨h1.trans h2, ?_, ?_⟩
  · have h := hbt l hl
    simp only [map_add,map_sub,map_mul,map_ofNat,he,hb',hu'] at h
    exact h
  · have h := hct l hl
    simp only [map_add,map_sub,map_mul,map_ofNat,hb',hu'] at h
    refine young h (le_trans ?_ h2)
    simp only [size, sizeSq, map_add, map_pow]
    linarith only [sq_nonneg (p.ev t l k.H), sq_nonneg (p.ev t l k.b), sq_nonneg (p.ev t l k.u)]

end System

end QS.SliceDrift
