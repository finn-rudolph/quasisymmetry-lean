module

public import QS.Proofs.AlgFastRowsMatrix

/-! Uniqueness through a finite order, with or without a polynomial
degree cutoff. Only the six free slots have to be supplied. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {n d i : ℤ}
  {p : PressureData} {s : ℝ} {w : Frame p s F} {a : Triple F}
  {J : Set ℝ} {f g : F⸨X⸩} {x : F}

structure Model (w : Frame p s F) (a : Triple F) (b : Budget F) (n d : ℤ) : Prop where
  stable : Stable b w.L
  pos : 0 < d
  X : Bound b n 0 a.X
  V : Bound b n 0 a.V
  U : Bound b n 0 a.U
  center : a.X.coeff 0 = 0 ∧ a.V.coeff 0 = 1 ∧ a.U.coeff 0 = 0
  nil : ∀ i, 0 < i → i ≤ n → Ends w.L (a.X.coeff i) ∧ Ends w.L (a.V.coeff i) ∧ Ends w.L (a.U.coeff i)
  x : Level b (1-d) ((w.X-a.X).coeff 1)
  v : ∀ i, i = 1 ∨ i = 2 → Level b (i-d) ((w.V-a.V).coeff i)
  u : ∀ i, i = 1 ∨ i = 3 ∨ i = 4 → Level b (i-d) ((w.U-a.U).coeff i)

structure Agrees (w : Frame p s F) (a : Triple F) (b : Budget F) (n d : ℤ) : Prop where
  X : Bound b n d (w.X-a.X)
  V : Bound b n d (w.V-a.V)
  U : Bound b n d (w.U-a.U)

private theorem compare_start (h : Regular f) (k : Regular g) (he : f.coeff 0 = g.coeff 0) :
    Bound b 0 d (f-g) := by
  constructor
  · intro i hi
    rw [coeff_sub,h _ hi,k _ hi,sub_zero]
  · intro i hi
    rw [coeff_sub]
    rcases hi.lt_or_eq with hi|rfl
    · rw [h _ hi,k _ hi,sub_zero]
      exact .zero _ _
    · rw [he,sub_self]
      exact .zero _ _

private theorem extendBound (h : Bound b (i-1) d f) (hi : Level b (i-d) (f.coeff i)) : Bound b i d f := by
  refine ⟨h.reg,fun j hj => ?_⟩
  rcases hj.lt_or_eq with hj|rfl
  · exact h.coeff j (by omega)
  · exact hi

theorem Model.probe (m : Model w a b n d) (hi : 0 < i) (hin : i-1 ≤ n)
    (ha : Agrees w a b (i-1) d) : Probe w a b i d
      ((w.X-a.X).coeff i) ((w.V-a.V).coeff i) ((w.U-a.U).coeff i) :=
  ⟨m.stable,
    ⟨hi,m.pos,m.X.cut hin,ha.X,m.center.1, by rw [snd_pair,sub_self]; exact .zero _ _⟩,
    ⟨hi,m.pos,m.V.cut hin,ha.V,m.center.2.1, by rw [snd_pair,sub_self]; exact .zero _ _⟩,
    ⟨hi,m.pos,m.U.cut hin,ha.U,m.center.2.2, by rw [snd_pair,sub_self]; exact .zero _ _⟩⟩

theorem Model.unique (m : Model w a b n d) (hc : Chart p J s) (hn : 0 ≤ n)
    (hs : Solves w a b n d) : Agrees w a b n d := by
  have h₀ : Agrees w a b 0 d :=
    ⟨compare_start w.regular.1 m.X.reg (w.center.1.trans m.center.1.symm),
      compare_start w.regular.2.1 m.V.reg (w.center.2.1.trans m.center.2.1.symm),
      compare_start w.regular.2.2 m.U.reg (w.center.2.2.trans m.center.2.2.symm)⟩
  suffices ∀ k : ℕ, (k:ℤ) ≤ n → Agrees w a b k d by
    simpa [Int.toNat_of_nonneg hn] using this n.toNat (by omega)
  intro k
  induction k with
  | zero => exact fun _ => h₀
  | succ k ih =>
    intro hk
    let r : ℤ := ↑(k+1:ℕ)
    have hr : 0 < r := by dsimp [r]; omega
    have ha : Agrees w a b (r-1) d := by
      rw [show r-1 = k by dsimp [r]; omega]
      exact ih (by omega)
    have hp := m.probe hr (by dsimp [r]; omega) ha
    have hsu : Solves w a b r d := ⟨hs.ric.cut hk,hs.q.cut hk,hs.c.cut hk⟩
    have he {f g : F⸨X⸩} (hf : Ends w.L (f.coeff r)) (hg : Ends w.L (g.coeff r)) :
        Ends w.L ((f-g).coeff r) := by
      rw [coeff_sub]
      exact (Ends.ring w.L).sub_mem hf hg
    obtain ⟨ax,av,au⟩ := m.nil r hr hk
    obtain ⟨wx,wv,wu⟩ := w.nil r
    obtain ⟨hx,hv,hu⟩ := hp.resolve hc hsu (he wx ax) (he wv av) (he wu au)
      (fun h => by rw [h]; exact m.x) (m.v r) (m.u r)
    exact ⟨extendBound ha.X hx,extendBound ha.V hv,extendBound ha.U hu⟩

end

end QS.ParticularAlg.Fast.Rows
