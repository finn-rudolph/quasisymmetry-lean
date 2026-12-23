module

public import QS.Lib.ClockMixedPoleRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Lift the four normalized functions in the *same* local coordinate.
If a remainder is too large, one of minimal order supplies the scale
for a fractional variation. No completeness or discrete value group
assumption is needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock TaylorField IntermediateField

noncomputable section

def Fits {u : Curve} (w : EndPlace u) (m : ℕ) (x : Ser) (p : Polynomial ℂ) :=
  w.small ((x-ev u p) / q u^m)

variable {u : Curve} {w : EndPlace u}

theorem lift {x : Fin 4 → Ser} {a : Fin 4 → ℂ}
    (halg : ∀ i, x i ∈ u.E) (hc : ∀ i, w.small (x i - c (a i)))
    (hkill : ∀ (f : Gap w) (b : Fin 4 → ℂ), (∀ i, f.Has (x i) (a i) (b i)) → ∀ i, b i = 0)
    (m : ℕ) : ∃ p : Fin 4 → Polynomial ℂ, (∀ i, Fits w m (x i) (p i)) ∧
      ∀ i, (p i).natDegree ≤ m := by
  classical
  induction m with
  | zero =>
    exact ⟨fun i => Polynomial.C (a i),fun i => by simpa [Fits,ev_C] using hc i,
      fun i => by simp⟩
  | succ m ih =>
    obtain ⟨p,hp,hnat⟩ := ih
    let y := fun i => x i-ev u (p i)
    have hy (i) : y i ∈ u.E := sub_mem (halg i) (ev_mem _)
    have hn := pow_ne_zero (m+1) (q_ne u)
    have he (i) : y i / q u^(m+1) ∈ w.reg := by
      by_contra hb
      have hi : y i ≠ 0 := by
        intro hz
        exact hb (by rw [hz,zero_div]; exact w.reg.zero_mem)
      let s := Finset.univ.filter (fun j => y j ≠ 0)
      have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun j => w.o (y j)) ⟨i,hs⟩
      have hj' := (Finset.mem_filter.mp hj).2
      have hl : w.small (q u^(m+1)/y j) := by
        have hne : ¬ (0 ≤ w.o (y i / q u^(m+1))) := fun h => hb (Or.inr h)
        rw [w.law.div hi hn] at hne
        right
        rw [w.law.div hn hj']
        linarith [hmin i hs]
      let f : Gap w := ⟨m,y j,hy j,hj',hp j,hl⟩
      have hh (k) : y k / y j ∈ w.reg := by
        by_cases hk : y k = 0
        · rw [hk,zero_div]; exact w.reg.zero_mem
        right
        rw [w.law.div hk hj']
        exact sub_nonneg.mpr (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
      choose b h using fun k => w.residue (u.mem_E.mp (div_mem (hy k) (hy j)))
        (hh k) u.nz w.pole.ne
      have hz := hkill f b (fun k => ⟨hc k,p k,h k⟩) j
      have hj₀ := h j
      rw [hz,map_zero,sub_zero,div_self hj',← map_one c] at hj₀
      exact one_ne_zero hj₀.const_zero
    choose b h using fun i => w.residue (u.mem_E.mp (div_mem (hy i) (pow_mem (q_mem _) _)))
      (he i) u.nz w.pole.ne
    refine ⟨fun i => p i + Polynomial.C (b i)*Polynomial.X^(m+1),?_,?_⟩
    case refine_2 =>
      intro i
      apply Polynomial.natDegree_add_le _ _ |>.trans
      refine max_le (Nat.le_succ_of_le (hnat i)) ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
      rw [Polynomial.natDegree_X_pow]
    intro i
    unfold Fits
    convert h i using 1
    rw [map_add,map_mul,map_pow,ev_X,ev_C]
    unfold y
    field_simp
    ring

end

end QS.ClockCurve.Curve.Mixed

public section

namespace QS.ClockCurve.Curve.Mixed

open ActiveClock TaylorField IntermediateField

variable {u : Curve} {w : EndPlace u} {r L t : ℂ}

theorem Root.lift (hr : Root u.g) (h : Expansion w r L t) (ht : t ≠ 0) (hn : r ≠ 0)
    (m : ℕ) :
    ∃ x P y z, Fits w m u.x x ∧ Fits w m u.P P ∧ Fits w m (u.Y/u.k) y ∧
      Fits w m (u.z/u.k) z ∧ x.natDegree ≤ m ∧ P.natDegree ≤ m ∧
      y.natDegree ≤ m ∧ z.natDegree ≤ m := by
  let v : Fin 4 → Ser := ![u.x,u.P,u.Y/u.k,u.z/u.k]
  let a : Fin 4 → ℂ := ![-Complex.I*u.n,Complex.I*u.n,t,-u.n/(t*r)]
  have he (i) : v i ∈ u.E := by
    fin_cases i
    · exact u.state.2.2.2.1
    · exact div_mem (u.E_closed _ u.state.1) u.state.1
    · exact div_mem u.state.2.2.2.2.2 u.state.1
    · exact div_mem u.E_z u.state.1
  have hc (i) : w.small (v i - c (a i)) := by
    fin_cases i
    · exact h.jet_x.first h.hk
    · exact h.speed_small
    · exact h.jet_Y.first h.hk
    · exact (h.z_jet ht hn).first h.hk
  have hh (f : Gap w) (b : Fin 4 → ℂ) (hb : ∀ i, f.Has (v i) (a i) (b i)) (i) : b i = 0 := by
    obtain ⟨hl,ha,hy,hz⟩ := hr.kill h f (hb 0) (hb 1) (hb 2) (hb 3)
    fin_cases i
    · exact hl
    · exact ha
    · exact hy
    · exact hz
  obtain ⟨p,hp,hd⟩ := Mixed.lift he hc hh m
  exact ⟨p 0,p 1,p 2,p 3,hp 0,hp 1,hp 2,hp 3,hd 0,hd 1,hd 2,hd 3⟩

end QS.ClockCurve.Curve.Mixed

end
