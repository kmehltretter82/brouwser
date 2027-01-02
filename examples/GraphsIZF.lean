import BrouwserTests.Graphs
import Brouwser.IZF.Translate

-- All four proofs use only logic and the explicit graph premise.
#certify_theorem Brouwser.Examples.graphTotal using izf
#certify_theorem Brouwser.Examples.graphUnique using izf
#certify_theorem Brouwser.Examples.graphTransport using izf
#certify_theorem Brouwser.Examples.graphPreimage using izf
