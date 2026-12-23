module

public import QS.Lib.ActiveClockFieldTorsionFilter

/-! Kernel checks of weighted support and the three initial C forms. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Frame

open Packed

noncomputable section

def smallQ := fun d n : ℕ => Nat.ble n 2 && Nat.blt 2 (2*d+n)

def qlead := plus (plus (plus (plus (sq (v 45))
  (prod [const 5,v 45,v 46])) (times (const (-6)) (sq (v 46))))
  (prod [const 8,v 40,v 44,cube (v 45)])) (prod [const 3,v 2,sq (v 1),v 44])

def errQ := plus (times (const 4) qlead) (neg acc)

theorem acc_check : accepts errQ uv smallQ = true := by decide +kernel

def okC (d n : ℕ) := Nat.ble n (4+d) && Nat.ble 2 (2*d+n)
def slope (d n : ℕ) := Nat.beq n (4+d)
def center (d _ : ℕ) := Nat.beq d 0
def half (d n : ℕ) := Nat.beq (2*d+n) 2

theorem col_check : accepts col uv okC = true := by decide +kernel

def diag := prod [const (-13824),sq (v 45),plus (sq (v 45)) (const 1)]
def steep := prod [const (-3072),sq (sq (v 46)),
  plus (prod [const 608,v 40,v 44,v 46]) (const 17)]
def small := times (const (-768)) (plus (plus (times (const 5) (sq (v 45)))
  (prod [const 13,v 45,v 46])) (prod [const 10,v 2,sq (v 1),v 44]))

theorem diag_check : check ((keep col center).subst 46 (v 45)) diag = true := by
  decide +kernel

theorem steep_check :
    check ((keep col slope).subst 45 (times (const 2) (v 46))) steep = true := by
  decide +kernel

theorem small_check : check (keep col half) small = true := by decide +kernel

end

end QS.ActiveClock.Torsion.Frame
