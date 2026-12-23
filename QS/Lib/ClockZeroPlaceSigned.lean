module

public import QS.Lib.ClockZeroPlaceCombination
public import QS.Lib.ClockZeroPlaceOrder
public import QS.Lib.ParticularPlaceSelect
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Signed row input

Orders are taken only after the indicated exact identities on the
arclength jets. In particular removing the weight-four obstruction
sets both real coefficients to zero in the full row.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace PressurePlace.Face
  PressureInput Cert RowLift

noncomputable section

variable {u : Curve} {v : Place} {z : ℕ → Ser} {y : ℕ → ℂ}
  {l : Scales} {W : ℕ → Vec} {rs : List Vec} {a : Vec}
  {j : ℂ} {m : Code.Model} {p : CPoly} {f : Formula}

/-- Version of ParticularPlaceReduce over any field, applied below to Laurent series. -/
theorem cancel_ser {F : Type*} [Field F] (y : ℕ → F) {i j : ℕ} (hij : i ≠ j) (hy : y i * y j = 1) (m : ℕ) :
    mono y (cancelCode i j m) = mono y m := by
  have hc : cancelCode i j m = m - minD i j m * 256 ^ j - minD i j m * 256 ^ i := rfl
  rw [hc,minD_eq]
  set e := min (digit m i) (digit m j)
  obtain ⟨h1,h2⟩ := RowLiftAlt.mono_sub_units y (j := j) e m (min_le_right _ _)
  obtain ⟨h3,_⟩ := RowLiftAlt.mono_sub_units y (j := i) e (m - e * 256 ^ j)
    (by rw [h2 i hij]; exact min_le_left _ _)
  rw [h1,h3,mul_assoc,← mul_pow,hy,one_pow,mul_one]

theorem reduce_ser {F : Type*} [Field F] (y : ℕ → F) (hk : y 0 * y 1 = 1) (hn : y 2 * y 3 = 1)
    (hj : y 19 ^ 2 = -1) (p : CPoly) :
    eval y (PressurePlace.Face.reduce p) = eval y p := by
  rw [PressurePlace.Face.reduce,eval_sumAll]
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.map_cons,sumEval_cons,lower_eval y hj,ih]
    simp only [eval_cons,eval_nil,add_zero,redCode,cancel_ser y (by decide) hn,cancel_ser y (by decide) hk]

theorem kill_real (hj : j^2 = -1)
    (he : (u.d.profiles.I₂:ℂ)^2 - 3*j*u.B = 0) : u.B = 0 ∧ u.d.profiles.I₂ = 0 := by
  have hs : ((u.d.profiles.I₂ ^ 2 : ℝ) : ℂ) =
      ((0 : ℝ) : ℂ) + j * ((3 * u.d.profiles.b 1 1 : ℝ) : ℂ) := by
    push_cast
    unfold Curve.B at he
    linear_combination he
  obtain ⟨hB,hI⟩ := real_sign hj hs
  norm_num at hB hI
  simp [Curve.B,hB,hI]

theorem cut_row (hb : u.B = 0) (hi : u.d.profiles.I₂ = 0)
    (h : eval (PhaseTest.data u j) p = 0) : eval (PhaseTest.data u j) (cut p) = 0 := by
  have h26 : PhaseTest.data u j 26 = 0 := by
    change Pressure.taylorAt (fun _ => u.d.profiles.b 1 1) u.s = _
    rw [ActiveClock.taylor_const,show (u.d.profiles.b 1 1:ℂ) = 0 from hb,map_zero]
  have h35 : PhaseTest.data u j 35 = 0 := by
    change Pressure.taylorAt (fun _ => u.d.profiles.I₂) u.s = _
    rw [ActiveClock.taylor_const,hi,Complex.ofReal_zero,map_zero]
  rwa [eval_cut h26 h35]

theorem all_rows (u : Curve) (ch : Fast.Checks) (hj : j^2 = -1) :
    eval (PhaseTest.data u j) Code.q = 0 ∧ eval (PhaseTest.data u j) signedC = 0 ∧
    eval (PhaseTest.data u j) signedM = 0 ∧ eval (PhaseTest.data u j) signedN = 0 := by
  obtain ⟨hq,hc,_⟩ := PhaseTest.signed_rows u hj
  exact ⟨hq,hc,PhaseTest.change_zero ch.m hj u.four_rows.1.m,
    PhaseTest.change_zero ch.n hj u.four_rows.2⟩

def shifted (u : Curve) (j : ℂ) (e : ℤ) (i : ℕ) :=
  if i = 4 then u.shift (e*j) else PhaseTest.data u j i

theorem shift_frame {e : ℤ}
    (h : Frame u v (PhaseTest.data u j) y u.x u.p (PhaseTest.q u j)) :
    Frame u v (shifted u j e) y (u.shift (e*j)) u.p (PhaseTest.q u j) := by
  refine ⟨h.k,h.ki,?_,rfl,h.ep,h.eq,?_,?_⟩
  · intro i hi; rw [shifted,ite_eq_right (by omega)]; exact h.fixed _ hi
  · intro i hi; rw [shifted,ite_eq_right (by omega)]; exact h.pf i hi
  intro i hi; rw [shifted,ite_eq_right (by omega)]; exact h.qf i hi

theorem shifted_slots (u : Curve) (j : ℂ) (e : ℤ) :
    shifted u j e 0 = u.k ∧ shifted u j e 1 = u.k⁻¹ ∧
    shifted u j e 2 = c u.n ∧ shifted u j e 3 = (c u.n)⁻¹ ∧
    shifted u j e 19 = c j := by
  refine ⟨rfl,jet_k_inv u.hr u.hs,jet_n _ _,?_,rfl⟩
  change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) u.s = _
  rw [ActiveClock.taylor_const, Complex.ofReal_inv,map_inv₀]; rfl

theorem shifted_row {e : ℤ} (hm : moveOk e p = true) (hj : j^2 = -1)
    (h : eval (PhaseTest.data u j) p = 0) : eval (shifted u j e) (moved e p) = 0 := by
  obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp hm
  obtain ⟨h0,h1,h2,h3,h19⟩ := shifted_slots u j e
  have hk : shifted u j e 0 * shifted u j e 1 = 1 := by rw [h0,h1,mul_inv_cancel₀ u.nk]
  have hn : shifted u j e 2 * shifted u j e 3 = 1 := by rw [h2,h3,mul_inv_cancel₀ u.cn]
  have hj' : shifted u j e 19 ^ 2 = -1 := by rw [h19,← map_pow,hj,map_neg,map_one]
  rw [moved,reduce_ser _ hk hn hj',Formula.eval_poly _ hs,val_substitute _ _ hb]
  suffices (fun i => (translate e i).val (shifted u j e)) = PhaseTest.data u j by rwa [this]
  funext i
  by_cases hi : i = 4
  · subst i
    simp only [translate,ite_true,Formula.val,prod,List.foldr,num,power,Code.sq,Code.X,Code.J,
      Code.n,h19,h2,h1,Int.cast_one]
    change u.shift (e*j) + _ = u.x
    rw [shift,map_mul,map_mul,map_intCast,K]
    have hn' := u.nk
    field_simp
    ring
  simp only [translate,ite_eq_right hi,Formula.val,shifted]

namespace Code

def points (y : ℕ → ℂ) (m : Model) (Y : ℕ → ℂ) :=
  vals y (m.x.val Y) (m.p.val Y) (m.q.val Y) (m.mu.val Y) (m.a.val Y) (m.b.val Y)

variable {r s t d u' b : ℂ}

theorem test_ok (hh : test W rs a p m f = true) (hz : eval z p = 0)
    (hi : Inside l v rs) (hn : y 2*y 3 = 1) (h19 : y 19 = j) (hj : j^2 = -1)
    (hl : Slots l v W z (points y m (params y j r s t d u' b))) :
    f.val (params y j r s t d u' b) = 0 := by
  obtain ⟨hb,he⟩ := Bool.and_eq_true_iff.mp hh
  rw [← read_ok he hn h19 hj]
  exact hl.vanish hi hb hz

theorem combine_zero (hi : Inside l v rs) (h19 : y 19 = j)
    (hl : Slots l v W z (points y m (params y j r s t d u' b))) {ts : List Term}
    (hb : ts.all (Term.ok W rs) = true) (hz : ∀ t ∈ ts, eval z t.row = 0) :
    (combine W m ts).val (params y j r s t d u' b) = 0 := by
  let Y := params y j r s t d u' b
  induction ts with
  | nil => simp [combine,sum,zeroF,Formula.val]
  | cons e ts ih =>
    have he := (Bool.and_eq_true_iff.mp hb).1
    obtain ⟨hb',hg⟩ := Bool.and_eq_true_iff.mp he
    have hu := hl.vanish hi hb' (hz e (List.mem_cons_self ..))
    have ht : (Plug m (face W e.degree e.row)).val Y = 0 := by
      rw [Plug,val_substitute _ _ hg,src_val,vals_params h19]
      exact hu
    have hv := ih (Bool.and_eq_true_iff.mp hb).2 (fun t h => hz t (List.mem_cons_of_mem _ h))
    change (e.factor.val Y) * (Plug m (face W e.degree e.row)).val Y +
      (combine W m ts).val Y = 0
    rw [ht,mul_zero,zero_add]; exact hv

theorem checks_ok {ts : List Term} (hh : checks W rs m ts f = true)
    (hz : ∀ t ∈ ts, eval z t.row = 0)
    (hi : Inside l v rs) (hn : y 2*y 3 = 1) (h19 : y 19 = j) (hj : j^2 = -1)
    (hl : Slots l v W z (points y m (params y j r s t d u' b))) :
    f.val (params y j r s t d u' b) = 0 := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at hh
  let Y := params y j r s t d u' b
  have hk : Y 0*Y 1 = 1 := one_mul 1
  have hn' : Y 2*Y 3 = 1 := hn
  have hj' : Y 19^2 = -1 := hj
  rw [← Formula.eval_poly Y hh.1.2,← compact_val Y hk hn' hj',← hh.2,
    compact_val Y hk hn' hj',Formula.eval_poly _ hh.1.1.2]
  exact combine_zero hi h19 hl hh.1.1.1 hz

end Code

end

end QS.ClockCurve.Curve.ZeroPlace
