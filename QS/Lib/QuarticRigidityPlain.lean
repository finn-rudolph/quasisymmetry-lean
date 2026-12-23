module

public import QS.Lib.QuarticRigidityTerminal

/-! A version of the recurrence postponing both cancellations until the
checkpoint. In particular, only the requested degree is evaluated in
the two residuals. Used for the larger pressure rows. -/

@[expose] public section

namespace QS.Quartic.Tables

open QS.Cert PressureInput

noncomputable section

def xlP (n : ℕ) (I : Ins) (t : TTab) : TTab :=
  ⟨subO (addO (DO I.rs I.cs t.N) (mulO n I.k t.T)) (mulO n I.τ t.L),
    addO (DO I.rs I.cs t.L) (mulO n I.τ t.N),
    subO (addO oneO (DO I.rs I.cs t.T)) (mulO n I.k t.N)⟩

def wP (n : ℕ) (I : Ins) (t : TTab) : TTab :=
  ⟨addO (xlP n I t).N (mulO n I.speed (RO t.N)),
    addO (xlP n I t).L (mulO n I.speed (RO t.L)),
    addO (xlP n I t).T (mulO n I.speed (RO t.T))⟩

def detP (n : ℕ) (a b c : TTab) : OTab :=
  addO (addO (mulO n (subO (mulO n a.L b.T) (mulO n a.T b.L)) c.N)
      (mulO n (subO (mulO n a.T b.N) (mulO n a.N b.T)) c.L))
    (mulO n (subO (mulO n a.N b.L) (mulO n a.L b.N)) c.T)

def lonP (n : ℕ) (I : Ins) (t : TTab) : OTab :=
  subO (dotP n (wP n I t) (xlP n I t)) (mulO n I.density I.longitudinal)

def jacP (n : ℕ) (I : Ins) (t : TTab) : OTab :=
  subO (detP n (XuO t) (XvO t) (xlP n I t)) I.density

variable {x : ℕ → ℝ → ℝ} {J : Set ℝ} {d : PressureData}
  {n : ℕ} {I : Ins} {X : Pressure.Triple} {t : TTab}

theorem rep_xlP (hi : InsOk x J d n I) (h : RepT x J n X t) :
    RepT x J n (Pressure.Xl d X) (xlP n I t) :=
  ⟨rep_sub (rep_add (rep_D hi.env h.1) (rep_mul (hi.k n) h.2.2)) (rep_mul (hi.τ n) h.2.1),
    rep_add (rep_D hi.env h.2.1) (rep_mul (hi.τ n) h.1),
    rep_sub (rep_add rep_one (rep_D hi.env h.2.2)) (rep_mul (hi.k n) h.1)⟩

theorem rep_wP (hi : InsOk x J d n I) (h : RepT x J n X t) :
    RepT x J n (Pressure.W d X) (wP n I t) :=
  ⟨rep_add (rep_xlP hi h).1 (rep_mul hi.speed (rep_R h.1)),
    rep_add (rep_xlP hi h).2.1 (rep_mul hi.speed (rep_R h.2.1)),
    rep_add (rep_xlP hi h).2.2 (rep_mul hi.speed (rep_R h.2.2))⟩

theorem rep_lonP (hi : InsOk x J d n I) (h : RepT x J n X t) :
    Rep x J n (Pressure.longResidual d X) (lonP n I t) :=
  rep_sub (rep_dotP (rep_wP hi h) (rep_xlP hi h)) (rep_mul hi.density hi.longitudinal)

theorem rep_detP {a b c : Pressure.Triple} {ta tb tc : TTab} (ha : RepT x J n a ta)
    (hb : RepT x J n b tb) (hc : RepT x J n c tc) :
    Rep x J n (Pressure.det a b c) (detP n ta tb tc) :=
  rep_add (rep_add (rep_mul (rep_sub (rep_mul ha.2.1 hb.2.2) (rep_mul ha.2.2 hb.2.1)) hc.1)
      (rep_mul (rep_sub (rep_mul ha.2.2 hb.1) (rep_mul ha.1 hb.2.2)) hc.2.1))
    (rep_mul (rep_sub (rep_mul ha.1 hb.2.1) (rep_mul ha.2.1 hb.1)) hc.2.2)

theorem rep_jacP (hi : InsOk x J d n I) (h : RepT x J (n + 1) X t) :
    Rep x J n (Pressure.jacResidual d X) (jacP n I t) :=
  rep_sub (rep_detP (rep_Xu h) (rep_Xv h) (rep_xlP hi (h.mono (by omega)))) hi.density

theorem rep_beforeP (hi : InsOk x J d n I) (h : RepT x J B X t) (hn : n ≤ B) (h₂ : 2 ≤ n)
    {tt a b : OTab}
    (ht : Rep x J B (Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n) tt)
    (ha : eqvO (mulO B I.k2i (hcO n (lonP n I ⟨t.N, t.L, subO t.T tt⟩))) a = true)
    (hb : eqvO (mulO B I.k (intVO (Nat.factorial n)
      (hcO (n - 1) (jacP (n - 1) I ⟨addO t.N a, t.L, subO t.T tt⟩)))) b = true) :
    RepT x J B (Pressure.beforeFree d n X) ⟨addO t.N a, subO t.L b, subO t.T tt⟩ := by
  have g := hi.env.guards
  have hy : RepT x J B
      ⟨X.N, X.L, X.T - Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n⟩
      ⟨t.N, t.L, subO t.T tt⟩ := ⟨h.1, h.2.1, rep_sub h.2.2 ht⟩
  have hz : RepT x J B
      ⟨X.N + Pressure.axial (fun l => 1 / (2 * d.k l)) * Pressure.degreePart (Pressure.longResidual d
        ⟨X.N, X.L, X.T - Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n⟩) n,
        X.L, X.T - Pressure.scalar (1 / (n : ℝ)) * Pressure.degreePart (Pressure.euler d X) n⟩
      ⟨addO t.N a, t.L, subO t.T tt⟩ :=
    ⟨rep_add hy.1 (rep_eqv g (rep_mul (hi.k2i B)
      (rep_hc (n' := B) (rep_lonP hi (hy.mono hn)) le_rfl)) ha), hy.2.1, hy.2.2⟩
  exact ⟨hz.1, rep_sub hz.2.1 (rep_eqv g (rep_mul (hi.k B) (rep_intV (n := 63)
    (rep_hc (rep_jacP (hi.mono (k := n - 1) (by omega) (by omega)) (hz.mono (by omega))) le_rfl))) hb),
    hz.2.2⟩

end

end QS.Quartic.Tables
