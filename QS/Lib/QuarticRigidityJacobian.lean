module

public import QS.Lib.QuarticRigidityPlain

/-! Shape corrections. Computing the Jacobian through degree n-1 needs the
full degree n shape for Xu and Xv, and only its lower arclength jet for Xl. -/

@[expose] public section

namespace QS.Quartic.Tables

open QS.Cert PressureInput

noncomputable section

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData}
  {n : ℕ} {X : Pressure.Triple} {t : TTab}

def GoodA (x : ℕ → ℝ → ℝ) (J : Set ℝ) (d : PressureData) (n : ℕ) (t : TTab) (a : OTab) : Prop :=
  ∀ {X : Pressure.Triple}, RepT x J B X t →
    Rep x J B (Pressure.axial (fun l => 1 / (2 * d.k l)) *
      Pressure.degreePart (Pressure.longResidual d X) n) a

def lonOf (n : ℕ) (I : Ins) (w l : TTab) : OTab :=
  subO (dotP n w l) (mulO n I.density I.longitudinal)

theorem triple_check {s t : TTab} (hn : eqvO s.N t.N = true) (hl : eqvO s.L t.L = true)
    (ht : eqvO s.T t.T = true) : eqvT s t = true := by
  rw [eqvT, hn, hl, ht]; rfl

def clip (n : ℕ) (t : TTab) : TTab :=
  ⟨throughO n t.N, throughO n t.L, throughO n t.T⟩

def jacOf (n : ℕ) (I : Ins) (t l : TTab) : OTab :=
  subO (detP n (XuO t) (XvO t) l) I.density

def GoodB (x : ℕ → ℝ → ℝ) (J : Set ℝ) (d : PressureData) (n : ℕ) (t : TTab) (b : OTab) : Prop :=
  ∀ {X : Pressure.Triple}, RepT x J B X t →
    Rep x J B (Pressure.axial d.k *
      Pressure.integralV (Pressure.degreePart (Pressure.jacResidual d X) (n-1))) b

theorem truncate {f : Pressure.Poly} {s : OTab} (h : Rep x J n f s) :
    Rep x J n f (throughO n s) := by
  rcases s with _ | ⟨N,T⟩
  · trivial
  · change Rep x J n f (some (N, thT n T))
    simp only [Rep, TEq] at h ⊢
    intro l hl i j hij
    rw [coeff_tpoly_thT, ite_eq_left hij]
    exact h l hl i j hij

theorem rep_clip (h : RepT x J n X t) : RepT x J n X (clip n t) :=
  ⟨truncate h.1, truncate h.2.1, truncate h.2.2⟩

theorem rep_beforeAB (h : RepT x J B X t)
    {tt a b : OTab}
    (ht : Rep x J B (Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n) tt)
    (ha : GoodA x J d n ⟨t.N,t.L,subO t.T tt⟩ a)
    (hb : GoodB x J d n ⟨addO t.N a,t.L,subO t.T tt⟩ b) :
    RepT x J B (Pressure.beforeFree d n X) ⟨addO t.N a, subO t.L b, subO t.T tt⟩ := by
  have hy : RepT x J B
      ⟨X.N, X.L, X.T - Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n⟩
      ⟨t.N, t.L, subO t.T tt⟩ := ⟨h.1, h.2.1, rep_sub h.2.2 ht⟩
  have hz : RepT x J B
      ⟨X.N + Pressure.axial (fun l => 1 / (2 * d.k l)) * Pressure.degreePart (Pressure.longResidual d
        ⟨X.N, X.L, X.T - Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n⟩) n,
        X.L, X.T - Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n⟩
      ⟨addO t.N a, t.L, subO t.T tt⟩ :=
    ⟨rep_add hy.1 (ha hy), hy.2.1, hy.2.2⟩
  exact ⟨hz.1, rep_sub hz.2.1 (hb hz), hz.2.2⟩

end

end QS.Quartic.Tables
