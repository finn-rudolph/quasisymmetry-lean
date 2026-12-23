module

public import QS.Proofs.AlgFastRowsVariation
import Mathlib.Tactic.Ring

/-! The actual gradients of Riccati, Q and C at a possible
discrepancy. Higher jets are included for the residual. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert RowLift Symbols TrivSqZeroExt

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {n d : ℤ}
  {p : PressureData} {s : ℝ} {w : Frame p s F} {a : Triple F}
  {x v u : F} {J : Set ℝ}

/-- A comparison in which x,v,u represent the order-n differences. -/
structure Probe (w : Frame p s F) (a : Triple F) (b : Budget F) (n d : ℤ)
    (x v u : F) : Prop where
  stable : Stable b w.L
  X : Compare b n d w.X a.X (pair 0 x)
  V : Compare b n d w.V a.V (pair 1 v)
  U : Compare b n d w.U a.U (pair 0 u)

def linJet (L : Derivation ℂ F F) (n : ℤ) (v : F) (c : DualNumber F) : ℕ → DualNumber F
  | 0 => c
  | k+1 => jetD L n v (k+1) (linJet L n v c k)

def direction (w : Frame p s F) (n : ℤ) (x v u : F) : ℕ → DualNumber F
  | 0 => pair (algebraMap ℂ F w.κ) 0
  | 1 => pair (algebraMap ℂ F w.κ⁻¹) 0
  | 4 => pair 0 x
  | 5 => pair 1 (x+v)
  | 6 => linJet w.L n v (pair 1 (x+v)) 1
  | 7 => linJet w.L n v (pair 1 (x+v)) 2
  | 8 => linJet w.L n v (pair 1 (x+v)) 3
  | 9 => linJet w.L n v (pair 1 (x+v)) 4
  | 10 => linJet w.L n v (pair 1 (x+v)) 5
  | 12 => pair 0 u
  | 13 => linJet w.L n v (pair 0 u) 1
  | 14 => linJet w.L n v (pair 0 u) 2
  | 15 => linJet w.L n v (pair 0 u) 3
  | 16 => linJet w.L n v (pair 0 u) 4
  | 17 => linJet w.L n v (pair 0 u) 5
  | 23 | 24 => 0
  | i => pair (algebraMap ℂ F (constants p s i)) 0

theorem base (w : Frame p s F) (n : ℤ) (x v u : F) : Base (direction w n x v u) := by
  constructor
  · change (algebraMap ℂ F w.κ)^2 = -4
    rw [← map_pow,w.sq,map_neg,map_ofNat]
  all_goals simp only [direction, linJet, jet_fst,fst_pair,snd_pair]
  all_goals norm_num

namespace Probe

variable (h : Probe w a b n d x v u)
include h

theorem jets {f g : F⸨X⸩} {y : DualNumber F} (hy : Compare b n d f g y)
    (he : w.L y.fst = 0) (k : ℕ) :
    Compare b n d ((actual w).jet w.L f k) (a.jet w.L g k) (linJet w.L n v y k) := by
  suffices Compare b n d ((actual w).jet w.L f k) (a.jet w.L g k) (linJet w.L n v y k) ∧
      w.L (linJet w.L n v y k).fst = 0 from this.1
  induction k with
  | zero => exact ⟨hy,he⟩
  | succ k ih =>
    refine ⟨h.V.jet ih.1 h.stable ih.2 _, ?_⟩
    rw [linJet,jet_fst,w.L.leibniz,ih.2,w.L.map_natCast,smul_zero,smul_zero,add_zero]

theorem args (i : ℕ) : Compare b n d ((actual w).args w i) (a.args w i)
    (direction w n x v u i) := by
  have hp : Compare b n d (w.X+w.V) (a.X+a.V) (pair 1 (x+v)) := by
    have he : pair 0 x + pair 1 v = pair 1 (x+v) := by
      apply TrivSqZeroExt.ext <;> simp only [fst_add,snd_add,fst_pair,snd_pair,zero_add]
    rw [← he]
    exact h.X.add h.V
  have pp := h.jets hp (show w.L 1 = 0 from w.L.map_one_eq_zero)
  have tt := h.jets h.U (map_zero w.L)
  match i with
  | 0 | 1 | 2 | 3 | 11 | 18 | 19 | 20 | 21 | 22 | j+25 =>
    exact Compare.scalar h.X.hn h.X.hd _
  | 4 => exact h.X
  | 5 => exact hp
  | 6 => exact pp 1
  | 7 => exact pp 2
  | 8 => exact pp 3
  | 9 => exact pp 4
  | 10 => exact pp 5
  | 12 => exact h.U
  | 13 => exact tt 1
  | 14 => exact tt 2
  | 15 => exact tt 3
  | 16 => exact tt 4
  | 17 => exact tt 5
  | 23 | 24 => exact Compare.zero h.X.hn h.X.hd

theorem ric (hc : Chart p J s) (hg : Bound b n d (a.ric w)) :
    Level b (n-d) (shift w.L (n-1) x) := by
  have hz (k : ℤ) (hk : 0 < k) := Compare.z (F := F) (b := b) h.X.hn h.X.hd hk
  have hf := Compare.scalar (F := F) (b := b) h.X.hn h.X.hd (p.profiles.n:ℂ)
  have hl := Compare.scalar (F := F) (b := b) h.X.hn h.X.hd (w.κ⁻¹)
  have h₂ := Compare.int (F := F) (b := b) h.X.hn h.X.hd 2
  rw [Int.cast_ofNat,Int.cast_ofNat] at h₂
  have hq := (((hz 6 (by decide)).mul (hl.pow 4)).neg.mul (hf.pow 2)).add
    ((hz 3 (by decide)).mul (((h₂.mul (hl.pow 2)).mul hf).mul h.U))
  have hs := (h.V.jet h.X h.stable (map_zero w.L) 1).sub
    ((h.X.pow 2).add (hq.add ((hz 2 (by decide)).mul (hf.pow 2))))
  have he := (hs.finish (ric_zero w hc) hg).neg
  simpa only [zero_mul,neg_zero,zero_add, jet_snd,snd_pair,fst_pair, snd_sub, snd_add, snd_zero,
    pow_two,DualNumber.snd_mul,mul_zero,add_zero,sub_zero,neg_neg,Nat.cast_one] using he

end Probe

end

end QS.ParticularAlg.Fast.Rows
