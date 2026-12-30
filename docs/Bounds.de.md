# Erreichbare untere Schranken und Zyklen

Dieser Beweis ersetzt die Zählung kürzester Anschlusswege durch die Menge der tatsächlich erreichbaren gemeinsamen unteren Schranken. Die Zyklusidee und das Lemma `orbit_hit_in_subset` stammen aus [Qwert-ly, R1](../OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean). Der Gleichheitsfall ist durch die [Vierminimaarbeit von vavo](https://github.com/vavo/open-math-agents-submissions/blob/c424f09ca7789495389c3e2795be7c406cc03e91/research/dual-reset-2866/four.md) angeregt. Hier funktioniert die Argumentation bei beliebig vielen Minimalpunkten.

Sei A ein stark zusammenhängender aperiodischer Automat mit n Zuständen und stabiler partieller Ordnung. Die Minimalpunkte L und Maximalpunkte U seien disjunkt. Setze M = |U|. Nehme an, kein Wort der Länge höchstens n − 1 synchronisiere.

## Direkte Zählung

Hₜ sei die Menge aller Zustände z, für die ein Wort der Länge höchstens t das Gesamtbild über z bringt. Für t < n ist Hₜ disjunkt zu U. Ist Hₜ nichtleer, gilt

    |Hₜ| + M ≤ t + 1.

Ein kürzester Anschlussweg von Hₜ nach U mit Länge ℓ hat ℓ verschiedene Zustände vor seinem Ziel. Diese liegen außerhalb von U und enthalten genau einen Punkt von Hₜ. Daraus folgen ℓ ≤ n + 1 − |Hₜ| − M und n ≤ t + ℓ. Die Wege zu den einzelnen Elementen von Hₜ brauchen nicht übereinzustimmen.

Hₜ ist nach unten abgeschlossen. Jeder Buchstabe schickt Hₜ in Hₜ₊₁. Projiziere jeden Buchstabenschritt ab einem Minimalpunkt auf einen beliebigen Minimalpunkt unter seinem Ziel. Da ein tatsächlicher Weg zwischen Minimalpunkten auch projiziert sein Ziel treffen muss, ist diese Projektion stark zusammenhängend. Jede nichtleere echte Teilmenge von L hat folglich einen ausgehenden projizierten Übergang.

Ist H_M nichtleer, so enthält es einen Minimalpunkt. Für 0 ≤ j < |L| wächst H_{M+j} bei jedem Schritt um mindestens einen Minimalpunkt, solange noch einer fehlt. Die obere Schranke erzwingt deshalb

    H_{M+j} ⊆ L,   |H_{M+j}| = j + 1.

Insbesondere bleibt im Vierminimafall nach einem ersten Treffer zu Zeit M genau das Profil (0,1,2,3) übrig. Nummeriere die Minimalpunkte nach ihrer ersten Eintrittszeit. Ein projizierter Buchstabe erhöht die Nummer um höchstens eins. Auf den ersten drei Punkten ist jeder projizierte Übergang tatsächlich ein Übergang zwischen Minimalpunkten. Ein nichttrivialer Zyklus nur dieser drei Punkte ist unmöglich.

## Ein nichttrivialer Zyklus ist auch zur Zeit M ausgeschlossen

Betrachte einen projizierten Zyklus C eines Buchstabens a mit mindestens zwei Punkten. Für ein beliebiges q ∈ Q gebe es nach einem Wort w der Länge höchstens M einen Punkt in C unter qw. Das ist insbesondere dann erfüllt, wenn die Projektion das ganze L auf eine Teilmenge von C bringt.

Die tatsächlichen a-Bahnen ab C stabilisieren sich in einem gemeinsamen Fixpunkt r über C. Denn c' ≤ ca für den projizierten Nachfolger c' von c, und die stabilisierten Punkte sind zyklisch vergleichbar. Nach Vielfachen der Zykluslänge steht der tatsächliche Punkt über dem jeweiligen Startpunkt. Setze

    D = {x | x ≤ r und es gibt c ∈ C mit c ≤ x},    k = |D|.

D enthält C und r. Es ist unter a abgeschlossen. Die stabilisierten a-Bahnen ab C haben r spätestens nach k − 1 Schritten erreicht. Folglich gehört r zu H_{M+k−1} und D ist in dieser Menge enthalten.

Ist C = L, so hätte bereits das leere Wort das ganze Bild über C gebracht. Das Zyklenlemma aus R1 genügt. Sonst wähle aus starkem Zusammenhang einen projizierten Übergang von einem c ∈ C zu einem j ∈ L außerhalb von C mit Buchstaben e. Dann gilt j ∉ D, da j minimal ist. D enthält höchstens einen Maximalpunkt, nämlich r. Somit ist k ≤ n − M. Ist r maximal, liefert das Wort mit anschließend k − 1 Wiederholungen von a bereits ein kurzes Resetwort. Andernfalls gilt sogar k ≤ n − M − 1.

Daher ist die obige Kardinalitätsschranke zu beiden Zeiten M + k − 1 und M + k anwendbar. Sie ergibt H_{M+k−1} = D und |H_{M+k}| ≤ k + 1. Wegen j ≤ ce ≤ re liegen sowohl j als auch re in der zweiten Menge außerhalb von D. Für re folgt dies daraus, dass re ≤ r zwar denkbar wäre, aber re als ein Punkt in D in H_{M+k−1} läge und dann auch j dort liegen müsste. Somit ist re = j. Jeder projizierte e-Nachfolger aus C liegt unter re und muss j sein. Insbesondere bringt we das Gesamtbild über j. Wegen k ≥ 2 gilt M + 1 ≤ M + k − 1, im Widerspruch zu j ∉ D.

Der Sonderfall eines Zweierzyklus ohne den bereits zu Zeit M erreichten Minimalpunkt benötigt allein die Gleichheit H_{M+k−1} = D. Der frühe Minimalpunkt müsste in D liegen. Die einzigen Minimalpunkte in D sind jedoch die Punkte von C. Dieser Sonderfall reicht für die Restprüfung in [FuenfRand.md](FourMinima.de.md).

## Konsequenz für die Randrechnung

Bei m = 4 und M = 5 liefern die drei Nachbarschaftsfälle aus [FuenfRand.md](FourMinima.de.md) eine gemeinsame untere Schranke zu Zeit fünf. Daher gilt das gesättigte Profil. Eine endliche Prüfung benötigt nur noch Buchstaben, die dieses Profil einhalten. Sie verwirft Einzelbilder i zu Zeiten kleiner als 5 + i und projizierte Zyklen zu Zeiten kleiner als fünf. Zusätzlich wird allein der Zyklus {2,3} zur Zeit fünf ausgeschlossen, wie im vorstehenden Sonderfall begründet. Die Ausgabe und die Lean-Nachweise sind gesondert auszuweisen.
