module

public import GoldbergRevisited.HexaBasic
public import GoldbergRevisited.HexaCertIX
public import GoldbergRevisited.Statement
public import GoldbergRevisited.HexaVI  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-IX (double triangular pyramid, 1/12 of a cube): fills space

The piece: the two ends `(1, 1, ±1)` of an edge of the cube `[-1, 1]³`, the centres `(1, 0, 0)`, `(0, 1, 0)` of the two
faces at that edge, and the centre `0` (M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §4 and
table p. 101: "one part per cube edge"). Twelve copies, one per edge, by the rotations of the cube, fill the cube;
the cubes fill space by `2ℤ³`. Certificate `hixCert` (`scripts/hexa_certs.py`), checked by `decide +kernel` in parts
(the rest, the reach by directions, the separation row by row).
-/

namespace GoldbergRevisited

open Set


/-! ## The piece -/

theorem hixCert_piece : hixCert.piece = goldberg6IX := by
  rw [Cert.piece, hullL, goldberg6IX]
  congr 1
  simp only [hixCert, hixCorners, cornerSet_cons, cornerSet_nil, insert_empty_eq, toSp_lit]
  norm_num

/-- **6-IX fills space** -/
theorem goldberg6IX_fillsSpace : FillsSpace goldberg6IX :=
  hixCert_piece ▸ Cert.fillsSpace hixCert_check

end GoldbergRevisited
