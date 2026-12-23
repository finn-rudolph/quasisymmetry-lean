module

public import QS.Proofs.AlgFastRowsInputs
public import QS.Proofs.AlgFastRowsModel
public import QS.Proofs.AlgFastRowsEliminate
import QS.Lib.CertSum

/-! Apply the checked high-weight table. The two annihilated
coefficients imply that the third spin slot is scalar. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {J : Set ℝ} {w : Frame p s F}

namespace Code

theorem high_assignment (hc : Chart p J s) (h : Seed w) :
    Assignment high (budget w) (read w) inputs ((table w).args w) := by
  have hx := Rep.rawVal (values h) (p := xTable) (by decide +kernel)
  have hv := Rep.rawVal (values h) (p := vTable) (by decide +kernel)
  have hu := Rep.rawVal (values h) (p := uTable) (by decide +kernel)
  have hp : Profiles p s (read w) := ⟨rfl,rfl,rfl,rfl,fun i => ⟨by simp,rfl⟩⟩
  have he : inputs = slots xTable vTable uTable (jets vTable (plus xTable vTable))
      (jets vTable uTable) := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
      16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | _+25 => rfl
  rw [he]
  have m := model h
  exact assign hc m.stable (values h) hp hx hv hu m.X m.V m.U
    (fun k _ _ => jet_rep (a := table w) (values h) h.slopes (hx.add hv) hv k)
    (fun k _ _ => jet_rep (a := table w) (values h) h.slopes hu hv k)

theorem solves (hc : Chart p J s) (h : Seed w) : Solves w (table w) (budget w) 14 2 := by
  have ha := high_assignment hc h
  refine ⟨ric h,?_,?_⟩
  · apply cancel (k := 4096) _ (by decide)
    rw [Nat.cast_ofNat]
    exact (ha.compiled fitsQ).finish ha.values (by decide) checkQ
  · apply cancel (k := 4096) _ (by decide)
    rw [Nat.cast_ofNat]
    exact (ha.compiled fitsC).finish ha.values (by decide) checkC

private theorem extract {y : ℕ → F} {q : Packed} {f : F⸨X⸩} {b : Budget F}
    (h : Bound b 14 3 f) (ha : Approx high b y q f) :
    Bound b 14 3 (val (atZ y) q) := by
  have he := h.sub ha.error
  rwa [sub_sub_cancel] at he

theorem checked_parts : (mTest.ok = true ∧ atCheck 8 m8 = true) ∧ atCheck 14 m14 = true := by
  have h := checkM
  simp only [Bool.and_eq_true] at h
  exact h

theorem checked_bound (hc : Chart p J s) (h : Seed w) :
    Bound (budget w) 14 3 (val (atZ (read w)) mTest) := by
  have hm := (model h).m_bound hc (solves hc h) (x_bound h)
  have hb := (Bound.int (F := F) (b := budget w) (n := 14) 4096).mul hm
  rw [zero_add,Int.cast_ofNat] at hb
  exact extract hb ((high_assignment hc h).compiled fitsM checked_parts.1.1)

theorem sample {r : Packed} {k : ℕ} {q : Packed} {x : F}
    (h : Bound (budget w) 14 3 (val (atZ (read w)) r))
    (hk : (k:ℤ) ≤ 14) (hc : check (raw (atOrder k r.terms)) q = true) (he : val (read w) q = 4096*12*x) :
    Level (budget w) (k-3) x := by
  have ht := h.coeff k hk
  rw [val_coeff] at ht
  have hv := check_eq (read w) (p := raw (atOrder k r.terms)) (q := q) hc
  change Cert.eval (read w) (atOrder k r.terms) = _ at hv
  rw [hv,he] at ht
  apply Level.cancel (k := 4096*12) _ (by decide)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  exact ht

end Code

open Code

theorem third (hc : Chart p J s) (h : Seed w) : Scalar (w.U.coeff 3) := by
  have hb := checked_bound hc h
  exact eliminate h.tilt h.nonzero
    (sample (k := 8) (q := m8) hb (by decide) checked_parts.1.2 (eight w))
    (sample (k := 14) (q := m14) hb (by decide) checked_parts.2 (fourteen w))

end

end QS.ParticularAlg.Fast.Rows
