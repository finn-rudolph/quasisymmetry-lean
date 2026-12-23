module

public import QS.Proofs.PlaceMixtureBoundAdvance

/-! Any finite number of coefficients of the actual half-speed jet
exists, and the original equations vanish on those coefficients.
We will use only the first ten in 1/k. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

def Solves (e : ℕ → ℂ) (s : Series) (m : ℕ) : Prop :=
  let a := pack e s
  ∀ i ≤ m, atC a formal.ric i = 0 ∧ atC a (formal.row 2 rowQ) i = 0 ∧
    atC a (formal.row 2 rowC) i = 0 ∧ atC a (formal.row 2 cleanM) i = 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t d : ℂ} {s : Series} {m : ℕ} {r : ℚ} {w : Triple ℂ}

theorem extend {s' : Series} {X : Seq} (nz : z ≠ 0)
    (ht : ∀ i ≤ m, atC (pack e s') X i = atC (pack e s) X i)
    (hd : atC (pack e s') X (m+1) = d)
    (hc : HasLimit v ((x-cut z (pack e s) X m)/z^(m+1)) d) :
    v (x-cut z (pack e s') X (m+1)) < v (z^(m+1)) := by
  rw [cut,cut_congr ht,hd,← sub_sub]
  exact (err (pow_ne_zero _ nz)).mp hc

theorem Source.close (l : Source h v x p Y e j t) (m : ℕ) :
    ∃ s, Close v k x p Y e j t s m := by
  induction m with
  | zero =>
    let s := fun _ : ℕ => init e j t
    refine ⟨s,rfl,?_,?_,?_⟩
    · rw [cut,(packed e s 0).1,pow_zero,map_one]; exact l.tilt
    · rw [cut,(packed e s 0).2.1,pow_zero,map_one]; exact l.speed
    rw [cut,(packed e s 0).2.2.1,pow_zero,map_one]; exact l.spin
  | succ m ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨w,hw⟩ := l.next hs
    let s' := fun i => if i ≤ m then s i else w
    have hu (i : ℕ) (hi : i ≤ m) : s' i = s i := if_pos hi
    have he : s' (m+1) = w := if_neg (by omega)
    have nz := inv_ne_zero l.motion.nk
    refine ⟨s',(hu 0 (Nat.zero_le _)).trans hs.head,?_,?_,?_⟩
    · apply extend nz _ _ hw.X
      · intro i hi; rw [(packed e s' i).1,hu i hi,(packed e s i).1]
      rw [(packed e s' _).1,he]
    · apply extend nz _ _ hw.V
      · intro i hi; rw [(packed e s' i).2.1,hu i hi,(packed e s i).2.1]
      rw [(packed e s' _).2.1,he]
    apply extend nz _ _ hw.U
    · intro i hi; rw [(packed e s' i).2.2.1,hu i hi,(packed e s i).2.2.1]
    rw [(packed e s' _).2.2.1,he]

theorem cut_zero {X : Seq} {a : ℕ → ℂ} (hv : IsPlace v) (sz : v z < 1) (nz : z ≠ 0)
    (hx : v (cut z a X m) < v (z^m)) : ∀ i ≤ m, atC a X i = 0 := by
  have he := lower hv sz nz hx
  induction m with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    simpa [cut] using he
  | succ m ih =>
    have hs : v (z^(m+1)) < v (z^m) := by
      rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) sz
    rw [cut] at hx he
    have hu := v.map_sub_lt (hx.trans hs) (smaller (hv.const_le (atC a X (m+1))) hs)
    rw [add_sub_cancel_right] at hu
    have hz := lower hv sz nz hu
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · rw [hz,zero_add] at he
      simpa [nz] using he
    exact ih hu hz i (by omega)

theorem vanish_early {a b : ℕ → ℂ} {X : Seq} {L : J}
    (st : Step v z f m r d) (hx : Track v z f m a b 0 X L) :
    ∀ i ≤ m, atC a X i = 0 := by
  have he := hx.bound
  rw [zero_sub,v.map_neg,cut] at he
  have hm := v.map_sub_lt (he.trans st.sf)
    (v.map_add_lt (smaller (st.place.const_le (atC a X (m+1))) (st.zs.trans_lt st.sf))
      (smaller (st.place.const_le (L.d.val b)) st.sf))
  rw [add_assoc,add_sub_cancel_right] at hm
  exact cut_zero st.place st.sz st.nz hm

theorem Source.series (l : Source h v x p Y e j t) (m : ℕ) :
    ∃ s : Series, s 0 = init e j t ∧ Solves e s m := by
  obtain ⟨s,hs⟩ := l.close (m+1)
  have nz := inv_ne_zero l.motion.nk
  have sz := limit_zero.mp (limit_inv_pole l.pole)
  have st : Step v k⁻¹ (k⁻¹^(m+1)) m (m+1) 1 := by
    have nn := pow_ne_zero (m+1) nz
    refine ⟨l.place,nz,sz,nn,?_,?_,?_⟩
    · rw [pow_succ,map_mul]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) sz
    · rw [div_self nn]; simp [HasLimit]
    rw [(ord_isOrder v).pow nz,mul_div_cancel_right₀ _ ((ord_pos nz).mpr sz).ne']
    push_cast; rfl
  have H := fit l (w := ⟨0,0,0⟩) (L := triX) hs.head st
    (by simpa using hs.X) (by simpa using hs.V) (by simpa using hs.U) rfl rfl rfl rfl
  have row {R : CPoly} (hb : Spec.goodRow weightB 2 R = true) (he : eval (jet h x p Y e) R = 0) :
      ∀ i ≤ m, atC (pack e s) (formal.row 2 R) i = 0 := by
    obtain ⟨_,hh,_⟩ := extract st H.inputs hb
    rw [he,mul_zero] at hh
    exact vanish_early st hh
  exact ⟨s,hs.head,fun i hi => ⟨vanish_early st H.ric_track i hi,row q_bound l.q i hi,
    row c_bound l.c i hi,row m_bound l.m i hi⟩⟩

end
end QS.PressurePlace.LiftJet.Line.Taylor.Bounded
