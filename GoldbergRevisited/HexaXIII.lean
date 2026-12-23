module

public import GoldbergRevisited.HexaVII
public import GoldbergRevisited.PentaPrisms
public import GoldbergRevisited.HexaRhombo  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Goldberg's 6-XIII (1/12 of the 16-faced space-filler) fills space

M. Goldberg, On the space-filling hexahedra, Geom. Dedicata 6 (1977) §7 and table p. 102: the 16-faced space-filler
(the Voronoi cell of the diamond structure; cap height 1/4 of the removed tetrahedra, study finding 4) is divided into
two seven-faced parts over its hexagons, and each part by three half-planes through its 3-fold axis and the cap
apexes. The seven-faced part is half of the rhombohedron `(-1, 1, 1)`, `(1, -1, 1)`, `(1, 1, -1)` (study finding 5),
so 6-XIII is the 6-VII piece of that rhombohedron (`r, s = -1, 1`), mirrored in the plane `y = z`
(`goldberg6XIII_eq`); it fills space by `goldberg6VII_fillsSpace` (every trigonal rhombohedron) and the mirror.
-/

namespace GoldbergRevisited

open Set

theorem goldberg6XIII_eq : goldberg6XIII = isoR swapYZ swapYZ_ortho 0 '' goldberg6VII (-1) 1 := by
  rw [goldberg6XIII, goldberg6VII, image_hull]
  congr 1
  simp only [image_insert_eq, image_singleton]
  have reorder : ({!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
      !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]} : Set Space) =
      {!₂[0, 0, 0], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
        !₂[-1 / 2, 1, 1], !₂[1, 1, -1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]} := by
    ext p; simp only [mem_insert_iff, mem_singleton_iff]; tauto
  rw [reorder]
  repeat' first | apply insert_eq_of | apply singleton_eq_of
  all_goals (ext i; fin_cases i <;> simp [isoR_coord, swapYZ] <;> norm_num)

/-- **6-XIII fills space** -/
theorem goldberg6XIII_fillsSpace : FillsSpace goldberg6XIII := by
  rw [goldberg6XIII_eq]
  exact fillsSpace_image _ (goldberg6VII_fillsSpace (-1) 1 (by norm_num) (by norm_num))

end GoldbergRevisited
