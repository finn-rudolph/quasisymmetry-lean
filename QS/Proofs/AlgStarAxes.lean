module

public import QS.Proofs.AlgStarSection
public import QS.Data.AlgStarAxes
public import QS.Lib.ParticularPlaceSubstitute
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Axis calculations at the star, after the two pressure pivots.
Each identity writes an integer multiple of a target times a power of
one nonzero coordinate in terms of the residual rows. A single extra
row can record an earlier consequence. See `QS.Data.AlgStarAxes` for the certificates. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open Cert PressurePlace

noncomputable section

namespace Axis

open Formula AxisData

variable {K : Type} [Field K]

/-- Delete precisely the terms killed by setting coordinate i to zero. -/
def erase (i : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ tail => bif Nat.beq (digit t.2 i) 0 then t :: tail else tail) p

theorem erase_val (u : ℕ → K) (i : ℕ) (hi : u i = 0) (p : CPoly) :
    Cert.eval u (erase i p) = Cert.eval u p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change Cert.eval u (bif Nat.beq (digit t.2 i) 0 then t :: erase i ts else erase i ts) = _
    rw [eval_cons u t ts]
    by_cases h : digit t.2 i = 0
    · rw [h,Nat.beq_refl,Bool.cond_true,eval_cons,ih]
    have hm : mono u t.2 = 0 := by
      rw [mono_eq_prod u (show t.2 ≤ t.2+i+1 by omega)]
      apply Finset.prod_eq_zero (Finset.mem_range.mpr (show i < t.2+i+1 by omega))
      rw [hi,zero_pow h]
    rw [Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h),Bool.cond_false,ih,hm,mul_zero,zero_add]

def mask : List ℕ → CPoly → CPoly
  | [],p => p
  | i::z,p => erase i (mask z p)

theorem mask_val (u : ℕ → K) (z : List ℕ) (hz : ∀ i ∈ z, u i = 0) (p : CPoly) :
    Cert.eval u (mask z p) = Cert.eval u p := by
  induction z with
  | nil => rfl
  | cons i z ih =>
    rw [mask,erase_val u i (hz i (by simp)),ih (fun j hj => hz j (List.mem_cons_of_mem _ hj))]

def pairs (z : List ℕ) (H : Formula) (cs : List (ℕ × CPoly)) : List (CPoly × CPoly) :=
  cs.map fun t => (t.2,bif Nat.blt t.1 24 then mask z (residualRow t.1) else H.poly)

def target (g w : Formula) (s : Certificate) : Formula :=
  mul (c (Int.ofNat s.2.1)) (mul (Face.power w s.1) g)

def check (z : List ℕ) (H g w : Formula) (s : Certificate) : Bool :=
  H.safe && (target g w s).safe && Nat.blt 0 s.2.1 &&
  checkSum (([(-1,0)],(target g w s).poly) :: pairs z H s.2.2)

variable {l : Slots K} {d h : K} (q : Constraints l d h)

include q in
theorem sum_zero (z : List ℕ) (H : Formula) (cs : List (ℕ × CPoly))
    (hz : ∀ i ∈ z, values l d h i = 0) (hs : H.safe = true) (hH : H.val (values l d h) = 0) :
    ((pairs z H cs).map fun t => Cert.eval (values l d h) t.1 * Cert.eval (values l d h) t.2).sum
      = 0 := by
  induction cs with
  | nil => rfl
  | cons t cs ih =>
    rw [pairs,List.map_cons,List.map_cons,List.sum_cons]
    rw [pairs] at ih
    rw [ih,add_zero]
    by_cases ht : Nat.blt t.1 24 = true
    · dsimp only
      rw [ht,Bool.cond_true,mask_val _ z hz,q.rows _ (Nat.blt_eq.mp ht),mul_zero]
    dsimp only
    rw [Bool.eq_false_iff.mpr ht,Bool.cond_false,eval_poly _ hs,hH,mul_zero]

include q in
theorem gives [CharZero K] (z : List ℕ) (H g w : Formula) (s : Certificate)
    (hz : ∀ i ∈ z, values l d h i = 0) (hH : H.val (values l d h) = 0)
    (hw : w.val (values l d h) ≠ 0) (e : check z H g w s = true) :
    g.val (values l d h) = 0 := by
  simp only [check,Bool.and_eq_true,Nat.blt_eq] at e
  have he := checkSum_sound (values l d h) _ e.2
  rw [List.map_cons,List.sum_cons,sum_zero q _ _ _ hz e.1.1.1 hH,add_zero] at he
  dsimp only at he
  rw [eval_cons,mono_zero,eval_nil,eval_poly _ e.1.1.2] at he
  have ht := (mul_eq_zero.mp he).resolve_left (by norm_num)
  rw [target,val,val,val,Face.val_power] at ht
  have hn : (↑(Int.ofNat s.2.1) : K) ≠ 0 :=
    Int.cast_ne_zero.mpr (Int.ofNat_ne_zero.mpr e.1.2.ne')
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hn)).resolve_left (pow_ne_zero _ hw)

def X := Formula.x 0
def Y := Formula.x 1
def B := Formula.x 2
def V := Formula.x 3
def A := Formula.x 4
def rad (u : Formula) := add (mul (c 16) A) (mul u u)
def disc := add (mul (c 16) V) (mul (c (-1)) (mul B (add B Y)))

-- Check the largest tilt witness, with 110 terms against ten rows.
set_option maxHeartbeats 2000000 in
theorem tiltB_check : check [1] (c 0) B X tiltB = true := by decide +kernel

theorem tiltA_check : check [1,2] (c 0) (rad X) X tiltA = true := by decide +kernel

theorem tiltV_check : check [1,2] (rad X) V X tiltV = true := by decide +kernel

-- The fourth power identity uses 74 terms against nine restricted rows.
set_option maxHeartbeats 2000000 in
theorem normA_check : check [0] (c 0) (Face.power (rad Y) 4) Y normA = true := by decide +kernel

theorem normV_check : check [0] (rad Y) (mul V disc) Y normV = true := by decide +kernel

theorem normB_check : check [0] (rad Y) (mul (add (mul (c 2) B) Y) disc) Y normB = true := by
  decide +kernel

theorem conicA_check : check [0,1] (c 0) A B conicA = true := by decide +kernel

theorem conicV_check :
    check [0,1] (c 0) (add (mul (c 16) V) (mul (c (-1)) (mul B B))) B conicV = true := by
  decide +kernel

theorem extra_check :
    check [0,1,2] (c 0) (add A (mul (c (-1)) V)) V extra = true := by decide +kernel

theorem last_check :
    check [0,1,2,3] (c 0) (mul (c 240) (mul A A)) (c 1) last = true := by decide +kernel

theorem rad_val (u : Formula) (s : ℕ → K) : (rad u).val s = 16*s 4+(u.val s)^2 := by
  simp [rad,A,Formula.val,pow_two]

theorem disc_val : disc.val (values l d h) = l.discr := by
  simp [disc,B,V,Y,Formula.val,values,Slots.discr,sub_eq_add_neg]

end Axis

open Axis Formula

variable {K : Type} [Field K] [CharZero K] {l : Slots K} {d h : K} (q : Constraints l d h)

include q

/-- Solve for B first to reduce the last two tilt identities to three variables. -/
theorem Constraints.tilt (hy : l.y = 0) (hx : l.x ≠ 0) :
    16*l.a+l.x^2 = 0 ∧ l.v = 0 ∧ l.b = 0 := by
  have hb : l.b = 0 := gives q _ _ _ _ _ (by simp [values,hy]) (by simp [val]) (show Axis.X.val (values l d h) ≠ 0 from hx) tiltB_check
  have hz : ∀ i ∈ [1,2], values l d h i = 0 := by simp [values,hy,hb]
  have ha := gives q _ _ _ _ _ hz (by simp [val]) (show Axis.X.val (values l d h) ≠ 0 from hx) tiltA_check
  have hv := gives q _ _ _ _ _ hz ha (show Axis.X.val (values l d h) ≠ 0 from hx) tiltV_check
  rw [rad_val] at ha
  exact ⟨ha,hv,hb⟩

theorem Constraints.norm (hx : l.x = 0) (hy : l.y ≠ 0) :
    (16*l.a+l.y^2)^4 = 0 ∧ l.v*l.discr = 0 ∧ (2*l.b+l.y)*l.discr = 0 := by
  have hz : ∀ i ∈ [0], values l d h i = 0 := by simp [values,hx]
  have hw : Axis.Y.val (values l d h) ≠ 0 := hy
  have ha := gives q _ _ _ _ _ hz (by simp [val]) hw normA_check
  rw [Face.val_power] at ha
  have he := eq_zero_of_pow_eq_zero ha
  have hv := gives q _ _ _ _ _ hz he hw normV_check
  have hb := gives q _ _ _ _ _ hz he hw normB_check
  rw [rad_val] at ha
  rw [val,disc_val] at hv hb
  refine ⟨ha,hv,?_⟩
  simpa only [val,Int.cast_ofNat,Axis.B,Axis.Y,values] using hb

theorem Constraints.conic (hx : l.x = 0) (hy : l.y = 0) (hb : l.b ≠ 0) :
    l.a = 0 ∧ 16*l.v-l.b^2 = 0 := by
  have hz : ∀ i ∈ [0,1], values l d h i = 0 := by simp [values,hx,hy]
  have hw : Axis.B.val (values l d h) ≠ 0 := hb
  have ha := gives q _ _ _ _ _ hz (by simp [val]) hw conicA_check
  have hv := gives q _ _ _ _ _ hz (by simp [val]) hw conicV_check
  refine ⟨ha,?_⟩
  simpa [val,Axis.B,Axis.V,values,pow_two,sub_eq_add_neg] using hv

theorem Constraints.axes : l.Axes := by
  refine ⟨q.tilt,q.norm,q.conic,?_,?_⟩
  · intro hx hy hb hv
    have hz : ∀ i ∈ [0,1,2], values l d h i = 0 := by simp [values,hx,hy,hb]
    have he := gives q _ _ _ _ _ hz (by simp [val])
      (show Axis.V.val (values l d h) ≠ 0 from hv) extra_check
    apply sub_eq_zero.mp
    simpa [val,Axis.A,Axis.V,values,sub_eq_add_neg] using he
  intro hx hy hb hv
  have hz : ∀ i ∈ [0,1,2,3], values l d h i = 0 := by simp [values,hx,hy,hb,hv]
  have he := gives q _ _ _ _ _ hz (by simp [val]) (by simp [val]) last_check
  simpa [val,Axis.A,values,pow_two] using he

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
