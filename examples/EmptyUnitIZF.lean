import BrouwserTests.EmptyUnit
import Brouwser.IZF.Translate

-- IZF, Empty Set and (for Unit) Pairing. Exhibit D = ∅ or D = {∅}
-- together with the bounded translation of the corresponding theorem.
#certify_theorem Brouwser.Examples.emptyElim using izf
#certify_theorem Brouwser.Examples.unitUnique using izf
