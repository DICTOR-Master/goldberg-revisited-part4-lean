import GoldbergRevisited.HeptaStatement
import GoldbergRevisited.Basic
import GoldbergRevisited.Hepta7I
import GoldbergRevisited.Hepta7II
import GoldbergRevisited.Hepta7III
import GoldbergRevisited.Hepta7IIIC
import GoldbergRevisited.Hepta7IIIs
import GoldbergRevisited.Hepta7IIi
import GoldbergRevisited.Hepta7IIs
import GoldbergRevisited.Hepta7IV
import GoldbergRevisited.Hepta7IX
import GoldbergRevisited.Hepta7IXs
import GoldbergRevisited.Hepta7Is
import GoldbergRevisited.Hepta7V
import GoldbergRevisited.Hepta7VI
import GoldbergRevisited.Hepta7VII
import GoldbergRevisited.Hepta7VIII
import GoldbergRevisited.Hepta7VT
import GoldbergRevisited.Hepta7X0
import GoldbergRevisited.Hepta7XIII
import GoldbergRevisited.Hepta7XIIIT
import GoldbergRevisited.Hepta7XIV
import GoldbergRevisited.Hepta7XIV0
import GoldbergRevisited.Hepta7XIX
import GoldbergRevisited.Hepta7XV
import GoldbergRevisited.Hepta7XVI
import GoldbergRevisited.Hepta7XVIII
import GoldbergRevisited.Hepta7XVIIIQ
import GoldbergRevisited.Hepta7XVIIIT
import GoldbergRevisited.Hepta7XXI
import GoldbergRevisited.Hepta7XXII
import GoldbergRevisited.Hepta7XXIII
import GoldbergRevisited.Hepta7XXIX
import GoldbergRevisited.Hepta7XXVII
import GoldbergRevisited.Hepta7XXVIII
import GoldbergRevisited.Hepta7XXX
import GoldbergRevisited.Hepta7XXXII
import GoldbergRevisited.Hepta7XXXIV
import GoldbergRevisited.HeptaCell
import GoldbergRevisited.HeptaHalf
import GoldbergRevisited.HeptaHex
import GoldbergRevisited.HexaHouse
import GoldbergRevisited.HexaQuad
import GoldbergRevisited.PoincareCover
import GoldbergRevisited.PrismLift
import GoldbergRevisited.PrismVolume

namespace GoldbergRevisited

example : @Heptahedra.rdet = @GoldbergRevisited.rdet := rfl
example : @Heptahedra.hexPt = @GoldbergRevisited.hexPt := rfl
example : @Heptahedra.goldberg7I = @GoldbergRevisited.goldberg7I := rfl
example : @Heptahedra.splPts = @GoldbergRevisited.splPts := rfl
example : @Heptahedra.goldberg7Is = @GoldbergRevisited.goldberg7Is := rfl
example : @Heptahedra.cr2 = @GoldbergRevisited.cr2 := rfl
example : @Heptahedra.ConvexPos5 = @GoldbergRevisited.ConvexPos5 := rfl
example : @Heptahedra.t2A = @GoldbergRevisited.t2A := rfl
example : @Heptahedra.t2B = @GoldbergRevisited.t2B := rfl
example : @Heptahedra.t2C = @GoldbergRevisited.t2C := rfl
example : @Heptahedra.t2D = @GoldbergRevisited.t2D := rfl
example : @Heptahedra.t2E = @GoldbergRevisited.t2E := rfl
example : @Heptahedra.liftP = @GoldbergRevisited.liftP := rfl
example : @Heptahedra.t2S = @GoldbergRevisited.t2S := rfl
example : @Heptahedra.goldberg7II = @GoldbergRevisited.goldberg7II := rfl
example : @Heptahedra.goldberg7IIs = @GoldbergRevisited.goldberg7IIs := rfl
example : @Heptahedra.goldberg7IIi = @GoldbergRevisited.goldberg7IIi := rfl
example : @Heptahedra.sq3 = @GoldbergRevisited.sq3 := rfl
example : @Heptahedra.t3Pts = @GoldbergRevisited.t3Pts := rfl
example : @Heptahedra.t3 = @GoldbergRevisited.t3 := rfl
example : @Heptahedra.goldberg7III = @GoldbergRevisited.goldberg7III := rfl
example : @Heptahedra.t3CPts = @GoldbergRevisited.t3CPts := rfl
example : @Heptahedra.goldberg7IIIs = @GoldbergRevisited.goldberg7IIIs := rfl
example : @Heptahedra.t4Pts = @GoldbergRevisited.t4Pts := rfl
example : @Heptahedra.t4 = @GoldbergRevisited.t4 := rfl
example : @Heptahedra.goldberg7IV = @GoldbergRevisited.goldberg7IV := rfl
example : @Heptahedra.t4CPts = @GoldbergRevisited.t4CPts := rfl
example : @Heptahedra.goldberg7IVs = @GoldbergRevisited.goldberg7IVs := rfl
example : @Heptahedra.t5Pts = @GoldbergRevisited.t5Pts := rfl
example : @Heptahedra.t5 = @GoldbergRevisited.t5 := rfl
example : @Heptahedra.goldberg7V = @GoldbergRevisited.goldberg7V := rfl
example : @Heptahedra.t6A = @GoldbergRevisited.t6A := rfl
example : @Heptahedra.t6B = @GoldbergRevisited.t6B := rfl
example : @Heptahedra.t6C = @GoldbergRevisited.t6C := rfl
example : @Heptahedra.t6D = @GoldbergRevisited.t6D := rfl
example : @Heptahedra.t6E = @GoldbergRevisited.t6E := rfl
example : @Heptahedra.t6S = @GoldbergRevisited.t6S := rfl
example : @Heptahedra.goldberg7VI = @GoldbergRevisited.goldberg7VI := rfl
example : @Heptahedra.t7A = @GoldbergRevisited.t7A := rfl
example : @Heptahedra.t7B = @GoldbergRevisited.t7B := rfl
example : @Heptahedra.t7C = @GoldbergRevisited.t7C := rfl
example : @Heptahedra.t7D = @GoldbergRevisited.t7D := rfl
example : @Heptahedra.t7E = @GoldbergRevisited.t7E := rfl
example : @Heptahedra.t7S = @GoldbergRevisited.t7S := rfl
example : @Heptahedra.goldberg7VII = @GoldbergRevisited.goldberg7VII := rfl
example : @Heptahedra.t8A = @GoldbergRevisited.t8A := rfl
example : @Heptahedra.t8B = @GoldbergRevisited.t8B := rfl
example : @Heptahedra.t8C = @GoldbergRevisited.t8C := rfl
example : @Heptahedra.t8D = @GoldbergRevisited.t8D := rfl
example : @Heptahedra.t8E = @GoldbergRevisited.t8E := rfl
example : @Heptahedra.t8S = @GoldbergRevisited.t8S := rfl
example : @Heptahedra.goldberg7VIII = @GoldbergRevisited.goldberg7VIII := rfl
example : @Heptahedra.t9P0A = @GoldbergRevisited.t9P0A := rfl
example : @Heptahedra.t9P0B = @GoldbergRevisited.t9P0B := rfl
example : @Heptahedra.t9P0C = @GoldbergRevisited.t9P0C := rfl
example : @Heptahedra.t9P0D = @GoldbergRevisited.t9P0D := rfl
example : @Heptahedra.t9P0E = @GoldbergRevisited.t9P0E := rfl
example : @Heptahedra.t9P1A = @GoldbergRevisited.t9P1A := rfl
example : @Heptahedra.t9P1B = @GoldbergRevisited.t9P1B := rfl
example : @Heptahedra.t9P1C = @GoldbergRevisited.t9P1C := rfl
example : @Heptahedra.t9P1D = @GoldbergRevisited.t9P1D := rfl
example : @Heptahedra.t9P1E = @GoldbergRevisited.t9P1E := rfl
example : @Heptahedra.t9P2A = @GoldbergRevisited.t9P2A := rfl
example : @Heptahedra.t9P2E = @GoldbergRevisited.t9P2E := rfl
example : @Heptahedra.t9P2D = @GoldbergRevisited.t9P2D := rfl
example : @Heptahedra.t9P2C = @GoldbergRevisited.t9P2C := rfl
example : @Heptahedra.t9P2B = @GoldbergRevisited.t9P2B := rfl
example : @Heptahedra.t9P3A = @GoldbergRevisited.t9P3A := rfl
example : @Heptahedra.t9P3B = @GoldbergRevisited.t9P3B := rfl
example : @Heptahedra.t9P3C = @GoldbergRevisited.t9P3C := rfl
example : @Heptahedra.t9P3D = @GoldbergRevisited.t9P3D := rfl
example : @Heptahedra.t9P3E = @GoldbergRevisited.t9P3E := rfl
example : @Heptahedra.t9P4A = @GoldbergRevisited.t9P4A := rfl
example : @Heptahedra.t9P4E = @GoldbergRevisited.t9P4E := rfl
example : @Heptahedra.t9P4D = @GoldbergRevisited.t9P4D := rfl
example : @Heptahedra.t9P4C = @GoldbergRevisited.t9P4C := rfl
example : @Heptahedra.t9P4B = @GoldbergRevisited.t9P4B := rfl
example : @Heptahedra.t9P5A = @GoldbergRevisited.t9P5A := rfl
example : @Heptahedra.t9P5B = @GoldbergRevisited.t9P5B := rfl
example : @Heptahedra.t9P5C = @GoldbergRevisited.t9P5C := rfl
example : @Heptahedra.t9P5D = @GoldbergRevisited.t9P5D := rfl
example : @Heptahedra.t9P5E = @GoldbergRevisited.t9P5E := rfl
example : @Heptahedra.t9S = @GoldbergRevisited.t9S := rfl
example : @Heptahedra.goldberg7IX = @GoldbergRevisited.goldberg7IX := rfl
example : @Heptahedra.goldberg7IXs = @GoldbergRevisited.goldberg7IXs := rfl
example : @Heptahedra.houseQpts = @GoldbergRevisited.houseQpts := rfl
example : @Heptahedra.goldberg7X = @GoldbergRevisited.goldberg7X := rfl
example : @Heptahedra.goldberg7X0 = @GoldbergRevisited.goldberg7X0 := rfl
example : @Heptahedra.hexPts = @GoldbergRevisited.hexPts := rfl
example : @Heptahedra.hexQ = @GoldbergRevisited.hexQ := rfl
example : @Heptahedra.goldberg7XI = @GoldbergRevisited.goldberg7XI := rfl
example : @Heptahedra.goldberg7XII = @GoldbergRevisited.goldberg7XII := rfl
example : @Heptahedra.beePts = @GoldbergRevisited.beePts := rfl
example : @Heptahedra.bee = @GoldbergRevisited.bee := rfl
example : @Heptahedra.goldberg7XIII = @GoldbergRevisited.goldberg7XIII := rfl
example : @Heptahedra.goldberg7XIII0 = @GoldbergRevisited.goldberg7XIII0 := rfl
example : @Heptahedra.augPts = @GoldbergRevisited.augPts := rfl
example : @Heptahedra.augDS = @GoldbergRevisited.augDS := rfl
example : @Heptahedra.goldberg7XIV = @GoldbergRevisited.goldberg7XIV := rfl
example : @Heptahedra.goldberg7XIV0 = @GoldbergRevisited.goldberg7XIV0 := rfl
example : @Heptahedra.rhPts = @GoldbergRevisited.rhPts := rfl
example : @Heptahedra.rhCell = @GoldbergRevisited.rhCell := rfl
example : @Heptahedra.goldberg7XV = @GoldbergRevisited.goldberg7XV := rfl
example : @Heptahedra.ppd = @GoldbergRevisited.ppd := rfl
example : @Heptahedra.ppdCentre = @GoldbergRevisited.ppdCentre := rfl
example : @Heptahedra.goldberg7XVI = @GoldbergRevisited.goldberg7XVI := rfl
example : @Heptahedra.t18gPts = @GoldbergRevisited.t18gPts := rfl
example : @Heptahedra.t18gen = @GoldbergRevisited.t18gen := rfl
example : @Heptahedra.quad18 = @GoldbergRevisited.quad18 := rfl
example : @Heptahedra.goldberg7XVIII = @GoldbergRevisited.goldberg7XVIII := rfl
example : @Heptahedra.goldberg7XVIII0 = @GoldbergRevisited.goldberg7XVIII0 := rfl
example : @Heptahedra.gabPts = @GoldbergRevisited.gabPts := rfl
example : @Heptahedra.gab = @GoldbergRevisited.gab := rfl
example : @Heptahedra.goldberg7XIX = @GoldbergRevisited.goldberg7XIX := rfl
example : @Heptahedra.cellPts = @GoldbergRevisited.cellPts := rfl
example : @Heptahedra.cell = @GoldbergRevisited.cell := rfl
example : @Heptahedra.goldberg7XX = @GoldbergRevisited.goldberg7XX := rfl
example : @Heptahedra.goldberg7XXI = @GoldbergRevisited.goldberg7XXI := rfl
example : @Heptahedra.toPts = @GoldbergRevisited.toPts := rfl
example : @Heptahedra.truncOct = @GoldbergRevisited.truncOct := rfl
example : @Heptahedra.wedge22 = @GoldbergRevisited.wedge22 := rfl
example : @Heptahedra.goldberg7XXII = @GoldbergRevisited.goldberg7XXII := rfl
example : @Heptahedra.goldberg7XXII0 = @GoldbergRevisited.goldberg7XXII0 := rfl
example : @Heptahedra.goldberg7XXIII = @GoldbergRevisited.goldberg7XXIII := rfl
example : @Heptahedra.goldberg7XXIV = @GoldbergRevisited.goldberg7XXIV := rfl
example : @Heptahedra.goldberg7XXV = @GoldbergRevisited.goldberg7XXV := rfl
example : @Heptahedra.goldberg7XXVI = @GoldbergRevisited.goldberg7XXVI := rfl
example : @Heptahedra.pinHPts = @GoldbergRevisited.pinHPts := rfl
example : @Heptahedra.pinH = @GoldbergRevisited.pinH := rfl
example : @Heptahedra.goldberg7XXVII = @GoldbergRevisited.goldberg7XXVII := rfl
example : @Heptahedra.goldberg7XXVII1 = @GoldbergRevisited.goldberg7XXVII1 := rfl
example : @Heptahedra.pin6HPts = @GoldbergRevisited.pin6HPts := rfl
example : @Heptahedra.pin6H = @GoldbergRevisited.pin6H := rfl
example : @Heptahedra.goldberg7XXVIII = @GoldbergRevisited.goldberg7XXVIII := rfl
example : @Heptahedra.goldberg7XXVIII1 = @GoldbergRevisited.goldberg7XXVIII1 := rfl
example : @Heptahedra.pin3HPts = @GoldbergRevisited.pin3HPts := rfl
example : @Heptahedra.pin3H = @GoldbergRevisited.pin3H := rfl
example : @Heptahedra.goldberg7XXIX = @GoldbergRevisited.goldberg7XXIX := rfl
example : @Heptahedra.goldberg7XXIX1 = @GoldbergRevisited.goldberg7XXIX1 := rfl
example : @Heptahedra.xxxPts = @GoldbergRevisited.xxxPts := rfl
example : @Heptahedra.xxx = @GoldbergRevisited.xxx := rfl
example : @Heptahedra.goldberg7XXX = @GoldbergRevisited.goldberg7XXX := rfl
example : @Heptahedra.xxxiPts = @GoldbergRevisited.xxxiPts := rfl
example : @Heptahedra.xxxi = @GoldbergRevisited.xxxi := rfl
example : @Heptahedra.goldberg7XXXI = @GoldbergRevisited.goldberg7XXXI := rfl
example : @Heptahedra.goldberg7XXXII = @GoldbergRevisited.goldberg7XXXII := rfl
example : @Heptahedra.halfPencil = @GoldbergRevisited.halfPencil := rfl
example : @Heptahedra.goldberg7XXXIII = @GoldbergRevisited.goldberg7XXXIII := rfl
example : @Heptahedra.capPrism1Pts = @GoldbergRevisited.capPrism1Pts := rfl
example : @Heptahedra.capPrism1 = @GoldbergRevisited.capPrism1 := rfl
example : @Heptahedra.wedge34 = @GoldbergRevisited.wedge34 := rfl
example : @Heptahedra.goldberg7XXXIV = @GoldbergRevisited.goldberg7XXXIV := rfl
example : @Heptahedra.capPrism2Pts = @GoldbergRevisited.capPrism2Pts := rfl
example : @Heptahedra.capPrism2 = @GoldbergRevisited.capPrism2 := rfl
example : @Heptahedra.goldberg7XXXIV1 = @GoldbergRevisited.goldberg7XXXIV1 := rfl
example : @Heptahedra.capPrism4Pts = @GoldbergRevisited.capPrism4Pts := rfl
example : @Heptahedra.capPrism4 = @GoldbergRevisited.capPrism4 := rfl
example : @Heptahedra.goldberg7XXXIV2 = @GoldbergRevisited.goldberg7XXXIV2 := rfl
example : @Heptahedra.goldberg7XXXV = @GoldbergRevisited.goldberg7XXXV := rfl

end GoldbergRevisited
