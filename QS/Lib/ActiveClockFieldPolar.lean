module

public import QS.Lib.ActiveClockFieldPacked
public import QS.Lib.ActiveClockFieldReduced

/-! Polar substitution in the *reduced* C and M rows. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift

noncomputable section

/-- Slots 40,41,42 are A,W,H. Slot 43 is 1/(24G). Slots 44 and 45
are the unknown lower parts of DA and DH in the two successive solves. -/
def A := v 40
def W := v 41
def H := v 42
def Z := v 43
def G := plus (sq (v 5)) (sq (v 12))

def p1 := plus (times A (v 5)) (neg (times W (v 12)))
def y1 := plus (times A (v 12)) (times W (v 5))
def dA (l : Packed) := plus (times (const (-2)) (sq A)) l
def dH (b : Packed) := plus (prod [const (-4), A, H]) b
def dZ := prod [const (-2), A, Z]

def flow (l b : Packed) : List (ℕ × Packed) :=
  [(0, raw rate_k), (1, raw rate_ki), (4, raw rate_x), (5, p1), (12, y1),
   (19, raw rate_a), (20, raw rate_b), (21, raw rate_c), (22, raw rate_d),
   (40, dA l), (41, H), (42, dH b), (43, dZ)]

def p2 (l : Packed) := p1.diff (flow l (v 45)) consts
def y2 (l : Packed) := y1.diff (flow l (v 45)) consts

def lower (l : Packed) : List (ℕ × Packed) :=
  [(6, p1), (13, y1), (7, p2 l), (14, y2 l)]

def q (l : Packed) := (raw jet_Q2_0).substs (lower l)
def L := prod [const (-3), Z, q (raw [])]

theorem q_pivot : check (q (v 44)) (plus (q (raw [])) (prod [const 8, G, v 44])) = true := by
  decide +kernel

def p3 (b : Packed) := (p2 L).diff (flow L b) consts
def y3 (b : Packed) := (y2 L).diff (flow L b) consts

def upper (b : Packed) : List (ℕ × Packed) := lower L ++ [(8, p3 b), (15, y3 b)]

def col (b : Packed) := (raw jet_C_0).substs (upper b)
def B := times Z (col (raw []))

theorem c_pivot :
    check (col (v 45)) (plus (col (raw [])) (prod [const (-24), G, v 45])) = true := by
  decide +kernel

theorem L_ok : L.ok = true := by decide +kernel

theorem B_ok : B.ok = true := by decide +kernel

/-- Keep the derivatives of L and B as separate slots for the M row.
The leading layers then need much smaller simultaneous substitutions. -/
def frame := flow (v 44) (v 45) ++ [(44, v 46), (45, v 47), (46, v 48)]

def lastJets := lower (v 44) ++
  [(8, (p2 (v 44)).diff frame consts), (15, (y2 (v 44)).diff frame consts)]

def M := (raw jet_M_0).substs lastJets

theorem m_ok : M.ok = true := by decide +kernel

end

end QS.ActiveClock.Polar
