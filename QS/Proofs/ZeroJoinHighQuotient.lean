module

public import QS.Proofs.ZeroJoinHighCore
public import QS.Proofs.ZeroJoinHighValues
public import QS.Proofs.ZeroJoinHighSpan
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! The coefficient ring and detectable multipliers. A jet is taken at a
sequence of points on slabs whose amplitudes go to zero. Away from this
sequence there is no uniform bound in these definitions. -/

@[expose] public section

namespace QS.Meridian.High

variable {A : Type} [CommRing A]
open Filter Topology

namespace Directions

variable (D : Directions A)

def restrict (C : Subring A) : Directions (D.ring C) where
  d i :=
    { toFun := fun x => ⟨D.d i x,Core.step x.property i⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  prod i x y := Subtype.ext (D.prod i x y)

theorem restrict_word (C : Subring A) (w : List Bool) (x : D.ring C) :
    ((D.restrict C).word w x : A) = D.word w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih _

def lift (I : Ideal A) : Directions (A ⧸ D.ideal I) where
  d i := QuotientAddGroup.lift (D.ideal I).toAddSubgroup
    ((Ideal.Quotient.mk (D.ideal I)).toAddMonoidHom.comp (D.d i))
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (D.d_mem i h))
  prod i x y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (Ideal.Quotient.mk (D.ideal I)) (D.prod i x y)

theorem word_mul_const {x : A} (hx : ∀ i, D.d i x = 0) (w : List Bool) (y : A) :
    D.word w (x*y) = x*D.word w y := by
  induction w generalizing y with
  | nil => rfl
  | cons i w ih =>
    change D.word w (D.d i (x*y)) = _
    rw [D.prod,hx,zero_mul,zero_add,ih]
    rfl

end Directions

structure Meter (A : Type) [CommRing A] where
  b : Size
  D : Directions A
  E : A →+* (ℕ → ℂ)
  moderate : ∀ x, b.Mod (E x)

namespace Meter

variable (m : Meter A)

def tiny : Ideal A where
  carrier := {x | m.b.Tiny (m.E x)}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact .zero _
  add_mem' := by
    intro x y hx hy
    change m.b.Tiny (m.E (x+y))
    rw [map_add]
    exact Size.Tiny.add hx hy
  smul_mem' x y hy := by
    change m.b.Tiny (m.E (x*y))
    rw [map_mul]
    exact Size.Tiny.mul hy (m.moderate x)

def conv : Subring A where
  carrier := {x | ∃ z, Tendsto (m.E x) atTop (𝓝 z)}
  zero_mem' := ⟨0,by rw [map_zero]; exact tendsto_const_nhds⟩
  one_mem' := ⟨1,by rw [map_one]; exact tendsto_const_nhds⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add]; exact ha.add hb⟩
  neg_mem' := by
    rintro x ⟨a,ha⟩
    exact ⟨-a,by rw [map_neg]; exact ha.neg⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,by rw [map_mul]; exact ha.mul hb⟩

def C := m.D.ring m.conv

theorem lim (x : m.C) : ∃ z, Tendsto (m.E x) atTop (𝓝 z) :=
  x.property []

noncomputable def ev : m.C →+* ℂ where
  toFun x := (m.lim x).choose
  map_zero' := tendsto_nhds_unique (m.lim 0).choose_spec (by
    change Tendsto (m.E 0) _ _; rw [map_zero]; exact tendsto_const_nhds)
  map_one' := tendsto_nhds_unique (m.lim 1).choose_spec (by
    change Tendsto (m.E 1) _ _; rw [map_one]; exact tendsto_const_nhds)
  map_add' x y := tendsto_nhds_unique (m.lim (x+y)).choose_spec (by
    change Tendsto (m.E (↑x+↑y)) _ _
    rw [map_add]; exact (m.lim x).choose_spec.add (m.lim y).choose_spec)
  map_mul' x y := tendsto_nhds_unique (m.lim (x*y)).choose_spec (by
    change Tendsto (m.E (↑x*↑y)) _ _
    rw [map_mul]; exact (m.lim x).choose_spec.mul (m.lim y).choose_spec)

theorem ev_lim (x : m.C) : Tendsto (m.E x) atTop (𝓝 (m.ev x)) := (m.lim x).choose_spec

def Sharp (x : A) := ∃ w z, z ≠ 0 ∧ Tendsto (m.E (m.D.word w x)) atTop (𝓝 z)

def dc : Directions m.C := m.D.restrict m.conv

theorem sharp_iff (x : m.C) : m.Sharp x ↔ x ∉ m.dc.ideal (RingHom.ker m.ev) := by
  have h (w) : Tendsto (m.E (m.D.word w x)) atTop (𝓝 (m.ev (m.dc.word w x))) := by
    rw [← m.D.restrict_word m.conv w x]
    exact m.ev_lim _
  constructor
  · rintro ⟨w,z,hz,ht⟩ hf
    exact hz ((tendsto_nhds_unique ht (h w)).trans (hf w))
  · intro hn
    by_contra he
    exact hn fun w => by
      change m.ev (m.dc.word w x) = 0
      exact by_contra fun hv => he ⟨w,_,hv,h w⟩

theorem sharp_mul {x y : m.C} (hx : m.Sharp x) (hy : m.Sharp y) :
    m.Sharp (x*y : m.C) := by
  rw [m.sharp_iff] at *
  intro h
  have h₁ : Directions.TorsionFree (RingHom.ker m.ev) := by
    intro n hn u hu
    rw [RingHom.mem_ker,map_mul,map_natCast] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by exact_mod_cast hn)
  have h₂ : ∀ {v : m.C} (n : ℕ), v^n ∈ RingHom.ker m.ev → v ∈ RingHom.ker m.ev := by
    intro v n hv
    rw [RingHom.mem_ker,map_pow] at hv
    exact eq_zero_of_pow_eq_zero hv
  refine hy (Directions.nonflat h₁ h₂ ?_ h)
  by_contra he
  refine hx fun w => ?_
  change m.ev (m.dc.word w x) = 0
  by_contra hw
  refine he ⟨w,fun u hu => ?_⟩
  rw [RingHom.mem_ker,map_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left hw

abbrev Q := A ⧸ m.D.ideal m.tiny
abbrev proj : A →+* m.Q := Ideal.Quotient.mk (m.D.ideal m.tiny)

theorem zero {x : A} : m.proj x = 0 ↔ m.D.Core (· ∈ m.tiny) x :=
  Ideal.Quotient.eq_zero_iff_mem

theorem nil {x : A} (hx : m.proj x = 0) : m.b.Tiny (m.E x) :=
  ((m.zero).mp hx).val

theorem regular {x : A} (hx : m.Sharp x) (y : m.Q) (h : m.proj x * y = 0) : y = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  change m.proj (x*y) = 0 at h
  have h₁ : Directions.TorsionFree m.tiny := by
    intro n hn u hu
    change m.b.Tiny (m.E ((n:A)*u)) at hu
    rw [map_mul,map_natCast] at hu
    exact Size.Tiny.cancel (v := (n:ℂ)) (by
      exact tendsto_const_nhds)
      (by exact_mod_cast hn) hu
  have h₂ : ∀ {v : A} (n : ℕ), v^n ∈ m.tiny → v ∈ m.tiny := by
    intro v n hv
    change m.b.Tiny (m.E (v^n)) at hv
    rw [map_pow] at hv
    exact Size.Tiny.root n hv
  obtain ⟨w,z,hz,hw⟩ := hx
  refine m.zero.mpr (Directions.nonflat (D := m.D) h₁ h₂ ⟨w,fun u hu => ?_⟩ (m.zero.mp h))
  change m.b.Tiny (m.E (m.D.word w x * u)) at hu
  rw [map_mul] at hu
  exact Size.Tiny.cancel hw hz hu

end Meter
end QS.Meridian.High
