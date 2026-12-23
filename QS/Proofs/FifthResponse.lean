module

public import QS.Proofs.FifthColumns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The three Expansions from an arbitrary representation of the lower forces.
Everything is in the orthonormal frame. Keep the four input arrays opaque. -/

@[expose] public section

namespace QS.Fifth

open Pressure Conic

noncomputable section

/-- All indexing uses actual disk v exponent. -/
abbrev Arr := ℕ → Pair

def sh (z : ℤ) (i : ℕ) : ℤ := z + 2*i

namespace Pair

def empty : Pair := ⟨0,0⟩
def minus (F G : Pair) : Pair := F.sum (G.scale (-1))

def rot (F : Arr) (i : ℕ) : Pair :=
  (if i=5 then empty else (F (i+1)).liftK.liftK.scale (i+1)).minus
    (if i=0 then empty else (F (i-1)).scale (6-i))

def timesTau (α ω : ℝ) (F : Pair) : Pair := (F.liftK.scale α).minus (F.scale ω)

def transport (A ω n : ℝ) (F : Arr) (i : ℕ) : Pair :=
  ((F i).dc A ω (sh (-19) i)).sum ((rot F i).scale n)

end Pair

/-- Pairs of the coefficients of Euler, longitudinal, Jacobian and terminal
on shape d 4. In particular C includes the division by 6. -/
structure Forces where
  E : Arr
  G : Arr
  J : Arr
  C : Arr

namespace Forces

variable (f : Forces)

def t (i : ℕ) : Pair := (f.E i).scale (-1/5)

def N (A ω n : ℝ) (i : ℕ) : Pair :=
  (((f.G i).sum (((f.t i).dc A ω (sh (-16) i)).scale 2)).sum
    ((Pair.rot f.t i).scale n)).scale (1/2)

def L (A ω n : ℝ) : Arr
  | 0 => Pair.empty
  | i+1 => (((f.J i).liftK.scale (-1/(i+1))).sum
      ((f.N A ω n i).scale (-(5-i)/(i+1)))).sum ((f.N A ω n (i+1)).timesB A)

def gN (A ω n α : ℝ) (i : ℕ) : Pair :=
  ((Pair.transport A ω n (f.N A ω n) i).sum (f.t i).liftK.liftK.liftK).minus
    ((f.L A ω n i).timesTau α ω)

def gL (A ω n α : ℝ) (i : ℕ) : Pair :=
  (Pair.transport A ω n (f.L A ω n) i).sum ((f.N A ω n i).timesTau α ω)

def c (A ω n α ε : ℝ) (i : ℕ) : Pair :=
  let T := f.t
  let M := f.N A ω n
  let B := f.L A ω n
  let U := f.gN A ω n α
  let V := f.gL A ω n α
  let a := (f.C i).liftK.scale 6
  let a := a.sum ((V i).scale (5-i))
  let a := a.minus (((V (i+1)).timesB A).scale (i+1))
  let a := a.minus ((U (i+1)).scale (i+1))
  let a := a.minus ((((M (i+1)).timesB A).liftK).scale (α*(i+1)))
  let a := a.sum ((((M i).liftK.scale α).sum ((M i).scale ε)).scale (5-i))
  let a := a.sum ((((B (i+1)).scale α).sum ((B (i+1)).liftK.scale ε)).liftK.scale (i+1))
  let a := a.sum (((B i).timesB A).scale (ε*(5-i)))
  a.minus ((T (i+1)).liftK.liftK.liftK.scale (i+1))

def q (A ω n α ε : ℝ) : Pair :=
  let Z := f.c A ω n α ε
  ((((Z 0).scale (4*n)).sum ((Z 1).dc A ω (-18))).sum
    (((Z 1).timesB A).scale (2*ε))).scale (1/6)

end Forces

variable {d : PressureData} {S : Set ℝ} {A ω : ℝ} {s : ℤ}
variable {z y : ℝ → ℝ} {F G : Pair} {i : ℕ}

theorem Rep.move (h : Rep d S ω s z F) {t : ℤ} (e : s = t) :
    Rep d S ω t z F := e ▸ h

theorem Rep.zero : Rep d S ω s (fun _ => 0) Pair.empty := by
  intro l hl
  simp [Pair.empty, Pair.atK]

theorem Rep.minus (hz : Rep d S ω s z F) (hy : Rep d S ω s y G) :
    Rep d S ω s (z-y) (F.minus G) := by
  refine (hz.add (hy.scale (-1))).congr ?_
  intro l hl
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem Rep.tau (hf : Rep d S ω s z F) (hc : Clock d S A ω) :
    Rep d S ω (s-2) (fun l => d.τ l * z l) (F.timesTau (alpha d A ω) ω) := by
  have ht := (hf.pow hc.reg (-2)).move (show s+(-2)=s-2 by ring)
  refine (((hf.lower hc.reg).scale (alpha d A ω)).minus (ht.scale ω)).congr ?_
  intro l hl
  simp only [Pi.sub_apply, hc.twist l hl, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  ring

theorem rot_rep {g : ℕ → ℝ → ℝ} {B : Arr}
    (hr : d.RegularOn S) (hg : ∀ j ≤ 5, Rep d S ω (sh s j) (g j) (B j))
    (hi : i ≤ 5) : Rep d S ω (sh s i-2) (rot5 g i) (Pair.rot B i) := by
  have ha : Rep d S ω (sh s i-2) (fun l => if i=5 then 0 else (i+1:ℝ)*g (i+1) l)
      (if i=5 then Pair.empty else (B (i+1)).liftK.liftK.scale (i+1)) := by
    by_cases h : i=5
    · simp only [h, ↓reduceIte]
      exact Rep.zero
    · simp only [h, ↓reduceIte]
      exact ((((hg (i+1) (by omega)).lower hr).lower hr).scale _).move (by unfold sh; omega)
  have hb : Rep d S ω (sh s i-2) (fun l => if i=0 then 0 else (6-i:ℝ)*g (i-1) l)
      (if i=0 then Pair.empty else (B (i-1)).scale (6-i)) := by
    by_cases h : i=0
    · simp only [h, ↓reduceIte]
      exact Rep.zero
    · simp only [h, ↓reduceIte]
      exact ((hg (i-1) (by omega)).scale _).move (by unfold sh; omega)
  exact ha.minus hb

theorem advect_rep {g : ℕ → ℝ → ℝ} {B : Arr}
    (hc : Clock d S A ω) (hg : ∀ j ≤ 5, Rep d S ω (sh (-19) j) (g j) (B j))
    (hi : i ≤ 5) :
    Rep d S ω (sh (-21) i) (fun l => deriv (g i) l + d.profiles.n * rot5 g i l)
      (Pair.transport A ω d.profiles.n B i) :=
  (((hg i hi).deriv hc.reg hc.orb).add
     ((rot_rep hc.reg hg hi).scale d.profiles.n)).move (by unfold sh; omega)

/-- Exactly the four promised lower representations, without test or pivot assumptions. -/
structure Represents (d : PressureData) (S : Set ℝ) (ω : ℝ) (X : Triple) (f : Forces) : Prop where
  E : ∀ i ≤ 5, Rep d S ω (sh (-16) i) (five (Pressure.euler d X) i) (f.E i)
  G : ∀ i ≤ 5, Rep d S ω (sh (-18) i) (five (longResidual d X) i) (f.G i)
  J : ∀ i < 5, Rep d S ω (sh (-16) i) (four (jacResidual d X) i) (f.J i)
  C : ∀ i < 5, Rep d S ω (sh (-18) i) (column d X 5 i) (f.C i)

namespace Represents

variable {X : Triple} {f : Forces}

theorem t (h : Represents d S ω X f) (i : ℕ) (hi : i ≤ 5) :
    Rep d S ω (sh (-16) i) (five (inc d 5 X).T i) (f.t i) := by
  refine ((h.E i hi).scale (-1/5)).congr ?_
  intro l hl
  change five (tang 5 (Pressure.euler d X)) i l = _
  rw [cf5_t _ hi]
  ring

theorem N (h : Represents d S ω X f) (hc : Clock d S A ω) (i : ℕ) (hi : i ≤ 5) :
    Rep d S ω (sh (-19) i) (five (inc d 5 X).N i) (f.N A ω d.profiles.n i) := by
  have hD := ((h.t i hi).deriv hc.reg hc.orb).move
    (show sh (-16) i-2=sh (-18) i by unfold sh; omega)
  have hR := (rot_rep hc.reg h.t hi).move
    (show sh (-16) i-2=sh (-18) i by unfold sh; omega)
  have he := ((((h.G i hi).add (hD.scale 2)).add (hR.scale d.profiles.n)).scale (1/2)).pow hc.reg (-1)
  refine (he.move (by unfold sh; omega)).congr ?_
  intro l hl
  change five (normN d 5 (longResidual d X) (inc d 5 X).T) i l = _
  rw [cf5_n _ _ _ hi]
  simp only [Pi.add_apply, zpow_neg, zpow_one, div_eq_mul_inv, mul_inv]
  ring

theorem L (h : Represents d S ω X f) (hc : Clock d S A ω) (i : ℕ) (hi : i ≤ 5) :
    Rep d S ω (sh (-19) i) (five (inc d 5 X).L i) (f.L A ω d.profiles.n i) := by
  cases i with
  | zero =>
    refine (Rep.zero (d := d) (S := S) (ω := ω) (s := sh (-19) 0)).congr ?_
    intro l hl
    exact cf5_l0 _ _ _ _
  | succ i =>
    have hJ := (((h.J i (by omega)).pow hc.reg 1).lower hc.reg).move
      (show sh (-16) i+1-2 = sh (-19) (i+1) by unfold sh; omega)
    have hN := ((h.N hc i (by omega)).pow hc.reg 2).move
      (show sh (-19) i+2 = sh (-19) (i+1) by unfold sh; omega)
    have he := ((hJ.scale (-1/(i+1))).add (hN.scale (-(5-i)/(i+1)))).add
      ((h.N hc (i+1) hi).b hc.orb)
    rw [Forces.L]
    refine he.congr ?_
    intro l hl
    change five (binL d 5 (jacResidual d X) (inc d 5 X).N) (i+1) l = _
    rw [cf5_l _ _ _ (by omega), hc.tilt l hl]
    simp only [Pi.add_apply, zpow_ofNat, b]
    have hk := (hc.reg.positive l hl).ne'
    field_simp
    ring

theorem gN (h : Represents d S ω X f) (hc : Clock d S A ω) (i : ℕ) (hi : i ≤ 5) :
    Rep d S ω (sh (-21) i) (five (velN d (inc d 5 X)) i)
      (f.gN A ω d.profiles.n (alpha d A ω) i) := by
  have ht := (((((h.t i hi).pow hc.reg 1).lower hc.reg).lower hc.reg).lower hc.reg).move
    (show sh (-16) i+1-2-2-2 = sh (-21) i by unfold sh; omega)
  have hτ := ((h.L hc i hi).tau hc).move
    (show sh (-19) i-2 = sh (-21) i by unfold sh; omega)
  refine (((advect_rep hc (h.N hc) hi).add ht).minus hτ).congr ?_
  intro l hl
  rw [cf5_velN _ _ hi]
  simp only [Pi.sub_apply, Pi.add_apply, zpow_one]

theorem gL (h : Represents d S ω X f) (hc : Clock d S A ω) (i : ℕ) (hi : i ≤ 5) :
    Rep d S ω (sh (-21) i) (five (velL d (inc d 5 X)) i)
      (f.gL A ω d.profiles.n (alpha d A ω) i) := by
  have hτ := ((h.N hc i hi).tau hc).move
    (show sh (-19) i-2 = sh (-21) i by unfold sh; omega)
  refine ((advect_rep hc (h.L hc) hi).add hτ).congr ?_
  intro l hl
  exact cf5_velL _ _ hi _

variable {B : Forces}

/-- Undivided columns obtained by differentiating only the shifted polynomial
pairs. The input C is still the lower terminal, with its factor of 1/6. -/
theorem pre (h : Represents d S ω (shape d 4) B) (hc : Clock d S A ω)
    (i : ℕ) (hi : i < 5) :
    Rep d S ω (sh (-20) i) (raw d 5 i)
      (B.c A ω d.profiles.n (alpha d A ω) (eps d ω) i) := by
  have ha := ((h.C i hi).lower hc.reg).move
    (show sh (-18) i-2 = sh (-20) i by unfold sh; omega)
  have hv := ((h.gL hc i hi.le).pow hc.reg 1).move
    (show sh (-21) i+1 = sh (-20) i by unfold sh; omega)
  have hv' := (((h.gL hc (i+1) hi).b hc.orb).pow hc.reg (-1)).move
    (show sh (-21) (i+1)+(-1) = sh (-20) i by unfold sh; omega)
  have hu := ((h.gN hc (i+1) hi).pow hc.reg (-1)).move
    (show sh (-21) (i+1)+(-1) = sh (-20) i by unfold sh; omega)
  have hM := ((((h.N hc (i+1) hi).b hc.orb).pow hc.reg (-1)).lower hc.reg).move
    (show sh (-19) (i+1)+(-1)-2 = sh (-20) i by unfold sh; omega)
  have hN₁ := (((h.N hc i hi.le).pow hc.reg 1).lower hc.reg).move
    (show sh (-19) i+1-2 = sh (-20) i by unfold sh; omega)
  have hN₂ := ((h.N hc i hi.le).pow hc.reg (-1)).move
    (show sh (-19) i+(-1) = sh (-20) i by unfold sh; omega)
  have hL₁ := (h.L hc (i+1) hi).pow hc.reg (-1)
  have hL₂ := (((h.L hc (i+1) hi).pow hc.reg 1).lower hc.reg).move
    (show sh (-19) (i+1)+1-2 = sh (-19) (i+1)+(-1) by ring)
  have hL := ((((hL₁.scale (alpha d A ω)).add (hL₂.scale (eps d ω))).lower hc.reg).move
    (show sh (-19) (i+1)+(-1)-2 = sh (-20) i by unfold sh; omega))
  have hB := (((h.L hc i hi.le).b hc.orb).pow hc.reg (-1)).move
    (show sh (-19) i+(-1) = sh (-20) i by unfold sh; omega)
  have hT := ((((h.t (i+1) hi).lower hc.reg).lower hc.reg).lower hc.reg).move
    (show sh (-16) (i+1)-2-2-2 = sh (-20) i by unfold sh; omega)
  have hn := (hN₁.scale (alpha d A ω)).add (hN₂.scale (eps d ω))
  have he := (((ha.scale 6).add (hv.scale (5-i))).minus (hv'.scale (i+1))).minus (hu.scale (i+1))
  have he' := (((he.minus (hM.scale (alpha d A ω * (i+1)))).add
    (hn.scale (5-i))).add (hL.scale (i+1))).add (hB.scale (eps d ω * (5-i)))
  refine (he'.minus (hT.scale (i+1))).congr ?_
  intro l hl
  rw [cf_raw hc hl hi]
  simp only [corrAt, Pi.add_apply, Pi.sub_apply, zpow_neg, zpow_one, b, div_eq_mul_inv]
  ring

theorem postQ (h : Represents d S ω (shape d 4) B) (hc : Clock d S A ω) :
    Rep d S ω (-20) (Q d 5)
      (B.q A ω d.profiles.n (alpha d A ω) (eps d ω)) := by
  have h₀ : Rep d S ω (-20) (raw d 5 0)
      (B.c A ω d.profiles.n (alpha d A ω) (eps d ω) 0) := h.pre hc 0 (by decide)
  have h₁ : Rep d S ω (-18) (raw d 5 1)
      (B.c A ω d.profiles.n (alpha d A ω) (eps d ω) 1) := h.pre hc 1 (by decide)
  have he := ((h₀.scale (4*d.profiles.n)).add (h₁.deriv hc.reg hc.orb)).add
    (((h₁.b hc.orb).pow hc.reg (-2)).scale (2*eps d ω))
  refine (he.scale (1/6)).congr ?_
  intro l hl
  have eq := post_Q hc.reg (by decide : 2 ≤ 5) hl
  rw [hc.pD hl, b] at eq
  simp only [Pi.add_apply, zpow_neg, zpow_ofNat]
  push_cast at eq
  linear_combination eq / 6

theorem postC (h : Represents d S ω (shape d 4) B) (hc : Clock d S A ω)
    {i : ℕ} (hi : 2 ≤ i) (hj : i < 5) :
    Rep d S ω (sh (-20) i) (Pressure.C d 5 i)
      ((B.c A ω d.profiles.n (alpha d A ω) (eps d ω) i).scale (1/6)) := by
  refine ((h.pre hc i hj).scale (1/6)).congr ?_
  intro l hl
  have he := post_C d hi hj l
  push_cast at he
  linear_combination he / 6

def qExp (h : Represents d S ω (shape d 4) B) (hc : Clock d S A ω) :
    Pressure.ConicExpansion d S ω (Q d 5) := (h.postQ hc).expand hc.reg

def c2Exp (h : Represents d S ω (shape d 4) B) (hc : Clock d S A ω) :
    Pressure.ConicExpansion d S ω (Pressure.C d 5 2) :=
  (((h.postC hc (by decide : 2 ≤ 2) (by decide)).lower hc.reg).lower hc.reg).expand hc.reg

def c3Exp (h : Represents d S ω (shape d 4) B) (hc : Clock d S A ω) :
    Pressure.ConicExpansion d S ω (Pressure.C d 5 3) :=
  ((((h.postC hc (by decide : 2 ≤ 3) (by decide)).lower hc.reg).lower hc.reg).lower hc.reg).expand hc.reg

end Represents

end

end QS.Fifth
