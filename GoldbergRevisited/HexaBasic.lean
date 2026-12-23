module

public import GoldbergRevisited.Transfer
public import GoldbergRevisited.CubePyramid
public import GoldbergRevisited.FamilyIII  -- lane import (scripts/chain_all.py)


@[expose] public section

/-!
# Goldberg Revisited, Part II: tools for the hexahedra

* `cornerSet_cons`, `cornerSet_nil`: the corner set of a list, point by point (any length).
* `Mot.yBlockOK`, `Mot.linR_diagL_yBlock`: a motion whose matrix maps the `y`-axis to itself and the `xz`-plane to
  itself commutes with every diagonal map `diag(d, μ, d)`, so a checked certificate is carried by such a map
  (`Cert.tiles_conj`) — used for our reconstruction 6-XX-0, the stretch of 6-XX along `y`.
* `Cert.reachOK_of`, `Cert.check_of_parts`: the reach check split by direction and the separation check by rows,
  so that each kernel evaluation of a large certificate stays small (the soundness is `Cert.check_of_rows`).
* `pt3_eq`: two points of space are equal when their coordinates are.
-/

namespace GoldbergRevisited

open Set

theorem cornerSet_nil : cornerSet ([] : List Q3) = ∅ := by
  ext z
  simp [cornerSet]

theorem cornerSet_cons (a : Q3) (L : List Q3) : cornerSet (a :: L) = insert (toSp a) (cornerSet L) := by
  ext z
  simp only [cornerSet, List.mem_cons, mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl (by rw [hv])
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨a, Or.inl rfl, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem cornerSet_singleton (a : Q3) : cornerSet [a] = {toSp a} := by
  rw [cornerSet_cons, cornerSet_nil, insert_empty_eq]

theorem insert_eq_of {a b : Space} {s t : Set Space} (h : a = b) (h' : s = t) : insert a s = insert b t := by
  rw [h, h']

theorem singleton_eq_of {a b : Space} (h : a = b) : ({a} : Set Space) = {b} := by
  rw [h]

theorem pt3_eq {a b c a' b' c' : ℝ} (h0 : a = a') (h1 : b = b') (h2 : c = c') :
    (!₂[a, b, c] : Space) = !₂[a', b', c'] := by
  subst h0 h1 h2; rfl

namespace Mot

/-- the matrix maps the `y`-axis to itself and the `xz`-plane to itself -/
def yBlockOK (M : Mot) : Bool :=
  M.A 0 1 == 0 && M.A 2 1 == 0 && M.A 1 0 == 0 && M.A 1 2 == 0

theorem linR_diagL_yBlock (M : Mot) (h : M.yBlockOK = true) (d μ : ℝ) (z : Space) :
    M.linR (diagL ![d, μ, d] z) = diagL ![d, μ, d] (M.linR z) := by
  simp only [yBlockOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h01, h21⟩, h10⟩, h12⟩ := h
  ext i
  fin_cases i <;> simp [linR_apply, diagL_apply, h01, h21, h10, h12] <;> ring

end Mot

namespace Cert

variable {c : Cert}

/-- the reach check, one direction at a time -/
theorem reachOK_of (h : ∀ r : Fin 3, (c.allCorners.all fun u => c.allCorners.all fun w =>
    decide (dotQ (c.dual r) u - dotQ (c.dual r) w < ((c.reach : ℚ) + 1) * c.delta)) = true) :
    c.reachOK = true :=
  List.all_eq_true.mpr fun r _ => h r

/-- the full check from its parts: the reach by directions, the separation by rows -/
theorem check_of_parts (h1 : (c.orthoOK && c.normalsOK && c.detOK && c.tetsIdxOK && c.tetSepOK && c.volOK) = true)
    (hr : c.reachOK = true) (h2 : ∀ i, c.sepRow i = true) : c.check = true := by
  apply check_of_rows _ h2
  simp only [Bool.and_eq_true] at h1 ⊢
  tauto

end Cert

end GoldbergRevisited
