module

public import QS.Proofs.AlgFastRowsLow
public import QS.Data.RowLiftJetN
import QS.Lib.CertSum

/-! Unrestricted indeterminates for the state and its logarithmic
derivatives through depth five. No assumptions about log degree. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed RowLift Symbols

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F} {f : F⸨X⸩} {q : Packed} {J : Set ℝ}

def chain (k : ℕ) := (List.range k).map fun i => (i+39,i+39+9)

def changeZ (q : Packed) := differentiate ((0,0)::chain 45) [1,2,4] q

theorem changed (w : Frame p s F) (q : Packed) :
    Gives (atZ (point w)) (changeZ q) (delta w.L (val (atZ (point w)) q)) := by
  apply Code.diff_val (atZ (point w)) (eulerD w.L)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · change delta w.L (single 1 1) = single 1 1
      rw [delta_single,Int.cast_one,one_mul,w.L.map_one_eq_zero,add_zero]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      change delta w.L (atZ _ (i+39)) = atZ _ (i+39+9)
      simp only [atZ,ite_eq_right (by omega : i+39 ≠ 0),ite_eq_right (by omega : i+39+9 ≠ 0),
        delta_single,Int.cast_zero,zero_mul,zero_add,next w (by omega : 39 ≤ i+39)]
  · intro i hi
    change delta w.L (atZ (point w) i) = 0
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    have hn : i ≠ 0 := by omega
    rw [atZ,ite_eq_right hn,delta_single,Int.cast_zero,zero_mul,zero_add]
    have he : w.L (point w i) = 0 := by
      rcases hi with rfl|rfl|rfl
      · exact w.first.1
      · exact w.first.2.1
      · exact w.first.2.2
    rw [he,map_zero]

theorem derivative (h : Rep low .plain (point w) q f) :
    Rep low .plain (point w) (changeZ q) (delta w.L f) := by
  intro ho
  have hp := ho
  simp only [changeZ,differentiate,Bool.and_eq_true] at hp
  have ha := h hp.1.1
  refine ⟨ha.bound.diff trivial,?_⟩
  rw [changed w q ho]
  convert ha.error.diff trivial using 1
  exact (map_sub (deltaAdd w.L) _ _).symm

def jet (a q : Packed) : ℕ → Packed
  | 0 => q
  | k+1 =>
    let g := jet a q k
    timesCut low a (plus (timesCut low (const (k+1:ℕ)) g) (Packed.neg (changeZ g)))

def x := series 0 1 39
def speed := series 1 2 40
def u := series 0 4 41

theorem repX (w : Frame p s F) : Rep low .plain (point w) x w.X :=
  series_rep (vals w).one w.regular.1 0 (j := 1) (k := 39) (by decide) (by decide)
    (by rw [w.center.1,Int.cast_zero]) rfl rfl rfl rfl

theorem repV (w : Frame p s F) : Rep low .plain (point w) speed w.V :=
  series_rep (vals w).one w.regular.2.1 1 (j := 2) (k := 40) (by decide) (by decide)
    (by rw [w.center.2.1,Int.cast_one]) rfl rfl rfl rfl

theorem repU (w : Frame p s F) : Rep low .plain (point w) u w.U :=
  series_rep (vals w).one w.regular.2.2 0 (j := 4) (k := 41) (by decide) (by decide)
    (by rw [w.center.2.2,Int.cast_zero]) rfl rfl rfl rfl

theorem jet_rep (h : Rep low .plain (point w) q f) (k : ℕ) :
    Rep low .plain (point w) (jet speed q k) ((actual w).jet w.L f k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hj := Rep.int low .plain (point w) (k+1:ℕ)
    rw [Int.cast_natCast] at hj
    rw [Triple.jet,step,sub_eq_add_neg]
    exact (repV w).mul (((hj.mul ih (vals w))).add (derivative ih).neg) (vals w)

def data := slots x speed u (jet speed (plus x speed)) (jet speed u) idx

theorem assignment (w : Frame p s F) (hc : Chart p J s) :
    Assignment low .plain (point w) data ((actual w).args w) :=
  assign (a := actual w) (w := w) (b := .plain) hc trivial (vals w) (profile w) (repX w) (repV w) (repU w)
    (bound w.regular.1) (bound w.regular.2.1) (bound w.regular.2.2)
    (fun i _ _ => jet_rep ((repX w).add (repV w)) i)
    (fun i _ _ => jet_rep (repU w) i)

def qr := compile low data 4 jet_Q2_0
def cr := compile low data 5 angularRow
def mr := compile low data 5 ParticularAlg.Rows.Mrow
def nr := compile low data 7 jet_N_0

theorem fitsN : fits 7 jet_N_0 = true := by decide +kernel

end

end QS.ParticularAlg.Fast.Rows.Code.Low
