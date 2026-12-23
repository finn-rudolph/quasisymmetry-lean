module

public import QS.Lib.RowLiftSound
public import QS.Lib.ShellCutRank

/-! Index the weight-15 monomials. Enumerate the exponents (x,u,v,a,s)
by increasing s, x+u+v, x+u, x. A check on this small list verifies
the closed formula for the index. Respectively, a block of fixed s
contains a tetrahedron of lattice points, a block of fixed x+u+v a
triangle, and a block of fixed x+u a segment. -/

@[expose] public section

namespace QS.IndependentClock.Shell.CutTest

open Cert

noncomputable section

def code (x u v a s : ℕ) : ℕ := x + 256 * (u + 256 * (v + 256 * (a + 256 * s)))

def codes (d : ℕ) : List ℕ :=
  (List.range (d/2+1)).flatMap fun s =>
    (List.range (d-2*s+1)).flatMap fun t =>
      (List.range (t+1)).flatMap fun b =>
        (List.range (b+1)).map fun x => code x (b-x) (t-b) (d-2*s-t) s

def good (d m : ℕ) :=
  Nat.blt m (256^5) &&
    Nat.beq (digit m 0 + digit m 1 + digit m 2 + digit m 3 + 2*digit m 4) d

theorem good_iff (d m : ℕ) : good d m = true ↔
    m < 256^5 ∧ digit m 0 + digit m 1 + digit m 2 + digit m 3 + 2*digit m 4 = d := by
  simp only [good, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]

theorem code_digits {x u v a s : ℕ} (h : x+u+v+a+2*s ≤ 15) :
    let m := code x u v a s
    m < 256^5 ∧ digit m 0 = x ∧ digit m 1 = u ∧ digit m 2 = v ∧
    digit m 3 = a ∧ digit m 4 = s := by
  simp only [digit, code, Nat.reducePow, Nat.mod_eq_sub_mul_div, Nat.div_div_eq_div_mul]
  omega

theorem code_good {d x u v a s : ℕ} (hd : d ≤ 15) (h : x+u+v+a+2*s = d) :
    good d (code x u v a s) = true := by
  obtain ⟨hm,hx,hu,hv,ha,hs⟩ := code_digits (h.le.trans hd)
  rw [good_iff, hx, hu, hv, ha, hs]
  exact ⟨hm,h⟩

theorem code_mem {d x u v a s : ℕ} (h : x+u+v+a+2*s = d) :
    code x u v a s ∈ codes d := by
  simp only [codes, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨s, by omega, x+u+v, by omega, x+u, by omega, x, by omega, ?_⟩
  congr 1 <;> omega

theorem good_of_mem {d m : ℕ} (hd : d ≤ 15) (h : m ∈ codes d) :
    good d m = true := by
  simp only [codes, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨s, hs, t, ht, b, hb, x, hx, rfl⟩ := h
  exact code_good hd (by omega)

theorem mem_of_good {d m : ℕ} (h : good d m = true) : m ∈ codes d := by
  obtain ⟨h₀, h₁⟩ := (good_iff d m).mp h
  have he : code (digit m 0) (digit m 1) (digit m 2) (digit m 3) (digit m 4) = m := by
    simp only [code, digit, Nat.reducePow]
    omega
  exact he ▸ code_mem h₁

theorem digit_small {d m : ℕ} (hd : d ≤ 15) (h : good d m = true) (i : ℕ) :
    digit m i ≤ 15 := by
  obtain ⟨hm, hw⟩ := (good_iff d m).mp h
  by_cases hi : i < 5
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> omega
  have hl := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))
  simp [digit, Nat.div_eq_of_lt hl]

theorem add_good {d e m k : ℕ} (hde : d+e = 15)
    (hm : good d m = true) (hk : good e k = true) :
    good 15 (m+k) = true ∧ ∀ i, digit m i + digit k i < 256 := by
  have h : ∀ i, digit m i + digit k i < 256 := fun i =>
    lt_of_le_of_lt (Nat.add_le_add (digit_small (by omega) hm i)
      (digit_small (by omega) hk i)) (by decide)
  refine ⟨(good_iff _ _).mpr ⟨?_, ?_⟩, h⟩
  · have h₁ := digit_small (by omega) hm 4
    have h₂ := digit_small (by omega) hk 4
    have h₃ := ((good_iff _ _).mp hm).1
    have h₄ := ((good_iff _ _).mp hk).1
    simp only [digit, Nat.reducePow] at h₁ h₂
    omega
  · simp only [digit_add m k h]
    have h₁ := ((good_iff _ _).mp hm).2
    have h₂ := ((good_iff _ _).mp hk).2
    omega

def tetra (t : ℕ) := t*(t+1)*(t+2)/6

def blocks (s : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i b => b + tetra (16-2*i)) s

def idx (m : ℕ) :=
  let x := digit m 0
  let b := x + digit m 1
  blocks (digit m 4) + tetra (b + digit m 2) + b*(b+1)/2 + x

theorem columns : (codes 15).map idx = List.range 2160 := by
  apply eq_of_beq
  decide +kernel

def atCol (i : ℕ) : ℕ := ((codes 15)[i]?).getD 0

theorem idx_spec {m : ℕ} (h : good 15 m = true) :
    idx m < 2160 ∧ atCol (idx m) = m := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (mem_of_good h)
  have hl : (codes 15).length = 2160 := by
    simpa using congrArg List.length columns
  have hl' : i < 2160 := by omega
  have hv : idx m = i := by
    rw [← he, ← List.getElem_map idx (l := codes 15) (h := by simpa using hi),
      List.getElem_of_eq columns, List.getElem_range]
  rw [hv, atCol, List.getElem?_eq_getElem hi, he]
  exact ⟨hl',rfl⟩

end
end QS.IndependentClock.Shell.CutTest
