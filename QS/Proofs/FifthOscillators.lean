module

public import QS.Proofs.FifthChart
import QS.Proofs.QuarticRigidityPhases
import Mathlib.Tactic.Ring

/-! The two transported quartic harmonics. Use the existing spin
decomposition and the same real and imaginary parts as Conic.rotate.
Full speed needs Z and Z², half speed needs Z² and Z⁴. -/

@[expose] public section

namespace QS.Fifth.Recode

open Cert Conic PressureInput Quartic.Tables

noncomputable section

def times (a b : CPoly × CPoly) : CPoly × CPoly :=
  (addP (mulP a.1 b.1) (negP (mulP a.2 b.2)), addP (mulP a.2 b.1) (mulP a.1 b.2))

def safe (a b : CPoly × CPoly) : Prop :=
  noCarry (orAll a.1) (orAll b.1) = true ∧ noCarry (orAll a.2) (orAll b.2) = true ∧
  noCarry (orAll a.2) (orAll b.1) = true ∧ noCarry (orAll a.1) (orAll b.2) = true

def Z : CPoly × CPoly := (reZ, imZ)
def Z₂ := times Z Z
def Z₄ := times Z₂ Z₂
def wave42 (s : Speed) := times (atom 53, atom 54) (if s.num = 1 then Z else Z₂)
def wave44 (s : Speed) := times (atom 55, atom 56) (if s.num = 1 then Z₂ else Z₄)

def Matches (x : ℕ → ℝ → ℝ) (J : Set ℝ) (u v : ℝ → ℝ) (a : CPoly × CPoly) : Prop :=
  ∀ l ∈ J, val x l a.1 = u l ∧ val x l a.2 = v l

structure Modes (d : PressureData) (J : Set ℝ) (s : Speed) (x : ℕ → ℝ → ℝ) : Prop where
  two : Matches x J (d.modes.a 4 2) (d.modes.b 4 2) (wave42 s)
  four : Matches x J (d.modes.a 4 4) (d.modes.b 4 4) (wave44 s)

variable {d : PressureData} {J : Set ℝ} {s : Speed} {A ω l₀ U V : ℝ}
    {x : ℕ → ℝ → ℝ} {u v f g : ℝ → ℝ} {a b : CPoly × CPoly}

private theorem times_eval (x : ℕ → ℝ → ℝ) (l : ℝ) (hs : safe a b) :
    val x l (times a b).1 = val x l a.1 * val x l b.1 - val x l a.2 * val x l b.2 ∧
    val x l (times a b).2 = val x l a.2 * val x l b.1 + val x l a.1 * val x l b.2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  simp only [times, val, eval_addP, eval_negP, eval_mulP _ _ _ h₁, eval_mulP _ _ _ h₂,
    eval_mulP _ _ _ h₃, eval_mulP _ _ _ h₄, sub_eq_add_neg, and_self]

private theorem Matches.square (h : Matches x J u v a) (hs : safe a a) :
    Matches x J (Quartic.reSq u v) (Quartic.imSq u v) (times a a) := by
  intro l hl
  obtain ⟨hu,hv⟩ := h l hl
  obtain ⟨hr,hi⟩ := times_eval x l hs
  rw [hr, hi, hu, hv, Quartic.reSq, Quartic.imSq]
  constructor <;> ring

private theorem Matches.apply_phase {p q : ℝ} {i j : ℕ} (h : Matches x J u v a)
    (hp : Quartic.Phases J u v f g p q) (hi : ∀ l, x i l = p) (hj : ∀ l, x j l = q)
    (hs : safe (atom i, atom j) a) : Matches x J f g (times (atom i, atom j) a) := by
  intro l hl
  obtain ⟨hu,hv⟩ := h l hl
  obtain ⟨hr,hm⟩ := times_eval x l hs
  simp only [hr, hm, hu, hv, val_atom, hi, hj, (hp l hl).1, (hp l hl).2, and_self]

private theorem match_Z (c : Amplitudes) :
    Matches (augmented d A ω U V c) J (ξ d A) (η d ω) Z := by
  intro l _
  constructor
  · simp only [Z, reZ, val, eval_cons, eval_nil, show 2 = 256 ^ 0 + 256 ^ 0 by decide,
      mono_add_unit _ (256 ^ 0) 0 (by decide), mono_unit]
    change (↑(1 : ℤ)) * (d.k l * d.k l) + ((↑(-1 : ℤ)) * A + 0) = d.k l ^ 2 - A
    push_cast
    ring
  · simp only [Z, imZ, val, eval_cons, eval_nil, mono_add_unit _ (256 ^ 0) 6 (by decide),
      mono_unit, Int.cast_one, one_mul, add_zero, eta_eq]
    rfl

theorem quartics (h : Arc d J s A ω l₀ U V) (hne : J.Nonempty) (hj : IsPreconnected J)
    (hs : s = .full ∨ s = .half) :
    ∃ c : Amplitudes, Modes d J s (augmented d A ω U V c) := by
  have hr := h.regular
  have ho := orbit hr h.conic
  have hz : Quartic.Spin J (2*ω) (ξ d A) (η d ω) := ho.spin
  have hn := ho.nonzero
  have hn' := Quartic.double_nonzero hn
  have h₂ := Quartic.spin_of_pair hr.isOpen
    (hr.modes 4 2 (by decide) (by unfold TransportPairs.slot; decide))
  have h₄ := Quartic.spin_of_pair hr.isOpen
    (hr.modes 4 4 (by decide) (by unfold TransportPairs.slot; decide))
  have hm (c : Amplitudes) : Matches (augmented d A ω U V c) J (ξ d A) (η d ω) Z := match_Z c
  have hm₂ (c : Amplitudes) := (hm c).square (by unfold safe; decide +kernel)
  rcases hs with rfl | rfl
  · have he : d.profiles.n = ω := by rw [h.conic.2.2.2.1]; norm_num [Speed.ratio, Speed.num, Speed.den]
    rw [he, show (↑(2:ℕ) : ℝ) = 2 by norm_num] at h₂
    rw [he, show (↑(4:ℕ) : ℝ)*ω = 2*(2*ω) by push_cast; ring] at h₄
    obtain ⟨p,q,hp⟩ := hz.phases h₂ hne hr.isOpen hj hn
    obtain ⟨r,t,ht⟩ := hz.double.phases h₄ hne hr.isOpen hj hn'
    let c : Amplitudes := ⟨p,q,r,t⟩
    exact ⟨c, (hm c).apply_phase (i := 53) (j := 54) hp (fun _ => rfl) (fun _ => rfl)
        (by unfold safe; decide +kernel),
      (hm₂ c).apply_phase (i := 55) (j := 56) ht (fun _ => rfl) (fun _ => rfl)
        (by unfold safe; decide +kernel)⟩
  · have he : d.profiles.n = 2*ω := by rw [h.conic.2.2.2.1]; norm_num [Speed.ratio, Speed.num, Speed.den]
    rw [he, show (↑(2:ℕ) : ℝ) = 2 by norm_num] at h₂
    rw [he, show (↑(4:ℕ) : ℝ)*(2*ω) = 2*(2*(2*ω)) by push_cast; ring] at h₄
    obtain ⟨p,q,hp⟩ := hz.double.phases h₂ hne hr.isOpen hj hn'
    obtain ⟨r,t,ht⟩ := hz.double.double.phases h₄ hne hr.isOpen hj (Quartic.double_nonzero hn')
    let c : Amplitudes := ⟨p,q,r,t⟩
    have hm₄ := (hm₂ c).square (by unfold safe; decide +kernel)
    exact ⟨c, (hm₂ c).apply_phase (i := 53) (j := 54) hp (fun _ => rfl) (fun _ => rfl)
        (by unfold safe; decide +kernel),
      hm₄.apply_phase (i := 55) (j := 56) ht (fun _ => rfl) (fun _ => rfl)
        (by unfold safe; decide +kernel)⟩

end

end QS.Fifth.Recode
