module

public import QS.Proofs.AlgFastRowsLowJet
import QS.Lib.CertSum

/-! The four state equations and the three projections used from N.
The row codes keep all multiplication and differentiation guards. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed RowLift Symbols

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F} {f : F⸨X⸩} {q : Packed} {y : ℕ → F} {J : Set ℝ}

def rr :=
  let z := v 0
  let n := v 6
  let l := v 8
  let mul := timesCut low
  let pow := power low
  plus (mul speed (plus (mul (const 1) x) (Packed.neg (changeZ x))))
    (Packed.neg (plus (pow x 2)
      (plus (plus (mul (Packed.neg (mul (pow z 6) (pow l 4))) (pow n 2))
        (mul (pow z 3) (mul (mul (mul (const 2) (pow l 2)) n) u))) (mul (pow z 2) (pow n 2)))))

theorem ric_rep (w : Frame p s F) :
    Rep low .plain (point w) rr ((actual w).ric w) := by
  have hv := vals w
  have hn : Rep low .plain (point w) (v 6) (algebraMap ℂ F⸨X⸩ (p.profiles.n:ℂ)) :=
    variable_rep (by decide) rfl
  have hl : Rep low .plain (point w) (v 8) (algebraMap ℂ F⸨X⸩ w.κ⁻¹) :=
    variable_rep (by decide) rfl
  have hz (k : ℕ) : Rep low .plain (point w) (power low (v 0) k) (mon F k) := by
    simpa only [← mon_pow,one_mul] using (Rep.vZ hv).pow hv k
  have ht : Rep low .plain (point w) (const 2) 2 := by simpa using Rep.int low .plain (point w) 2
  have hx := repX w
  unfold Triple.ric
  dsimp only [step,actual]
  rw [sub_eq_add_neg,sub_eq_add_neg,Nat.cast_one]
  exact ((repV w).mul (((Rep.one _ _ _).mul hx hv).add (derivative hx).neg) hv).add
    ((hx.pow hv 2).add (((((hz 6).mul (hl.pow hv 4) hv).neg.mul (hn.pow hv 2) hv).add
      ((hz 3).mul (((ht.mul (hl.pow hv 2) hv).mul hn hv).mul (repU w) hv) hv)).add
      ((hz 2).mul (hn.pow hv 2) hv))).neg

def pick (i : ℕ) (q : Packed) := Packed.mk (atOrder i q.terms) q.ok

theorem picked (h : Rep low .plain y q f) {i : ℕ} (hi : i ≤ 4) :
    Gives y (pick i q) (f.coeff i) := by
  intro ho
  have he := ((h ho).error.coeff i (by change (i:ℤ) ≤ 4; omega)).eq_zero
    (by change (i:ℤ)-5 < 0; omega)
  rw [coeff_sub,val_coeff,sub_eq_zero] at he
  exact he.symm

theorem zero_at (h : Rep low .plain y q f) (hf : f = 0) {i : ℕ} (hi : i ≤ 4) :
    Gives y (pick i q) 0 := by
  have he := picked h hi
  rwa [hf,coeff_zero] at he

def pilot (w : Frame p s F) := norm 7 ((actual w).args w) jet_N_0

structure Projections (w : Frame p s F) : Prop where
  first : (pilot w).coeff 1 = 0
  second : w.V.coeff 1 = 0 → (pilot w).coeff 2 = 0
  fourth : w.V.coeff 1 = 0 → w.U.coeff 2 = 0 →
    w.L (w.X.coeff 2) = 0 → w.L ((pilot w).coeff 4) = 0

structure Tests (w : Frame p s F) : Prop where
  ric : ∀ i, i ≤ 4 → Gives (point w) (pick i rr) 0
  radial : ∀ i, i ≤ 4 → Gives (point w) (pick i qr) 0
  spin : ∀ i, i ≤ 4 → Gives (point w) (pick i cr) 0
  moment : Gives (point w) (pick 4 mr) 0
  one : Gives (point w) (pick 1 nr) 0
  two : w.V.coeff 1 = 0 → Gives (point w) (pick 2 nr) 0
  four : w.V.coeff 1 = 0 → w.U.coeff 2 = 0 →
    w.L (w.X.coeff 2) = 0 → (pick 4 nr).ok = true → w.L (val (point w) (pick 4 nr)) = 0

theorem tests (hc : Chart p J s) (h : Projections w) : Tests w := by
  have ha := assignment w hc
  have hn : Rep low .plain (point w) nr (4096 * pilot w) := ha.compiled fitsN
  have hp (i : ℕ) (hi : i ≤ 4) (ho : (pick i nr).ok = true) :
      val (point w) (pick i nr) = (4096:F)*(pilot w).coeff i := by
    have he := picked hn hi ho
    rw [← Nat.cast_ofNat (R := F⸨X⸩) (n := 4096),coeff_nat,Nat.cast_ofNat] at he
    exact he
  refine ⟨fun _ hi => zero_at (ric_rep w) (ric_zero w hc) hi,
    fun _ hi => zero_at (ha.compiled fitsQ) (by rw [q_zero w hc,mul_zero]) hi,
    fun _ hi => zero_at (ha.compiled fitsC) (by rw [c_zero w hc,mul_zero]) hi,
    zero_at (ha.compiled fitsM) (by rw [m_zero w hc,mul_zero]) (by decide),?_,?_,?_⟩
  · intro ho
    rw [hp 1 (by decide) ho,Nat.cast_one,h.first,mul_zero]
  · intro hv ho
    rw [hp 2 (by decide) ho,Nat.cast_ofNat,h.second hv,mul_zero]
  · intro hv hu hx ho
    have he : w.L 4096 = 0 := by simpa using w.L.map_natCast 4096
    rw [hp 4 (by decide) ho,Nat.cast_ofNat,w.L.leibniz,h.fourth hv hu hx,
      he,smul_zero,smul_zero,add_zero]

end

end QS.ParticularAlg.Fast.Rows.Code.Low
