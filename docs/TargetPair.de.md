# Vier Minimalpunkte mit einem Paar als Ziel

## Satz

Ein stark zusammenhängender aperiodischer Automat habe eine stabile partielle Ordnung mit genau vier Minimalpunkten L und M ≥ 4 Maximalpunkten. Kein Minimalpunkt sei maximal, also n ≥ 8. Ein Buchstabe a und zwei Minimalpunkte p,q seien so beschaffen, dass jeder Punkt des Gesamtbildes Qa über p oder q liegt. Dann gibt es ein Resetwort mit höchstens n − 1 Buchstaben.

Die Bedingung ist insbesondere erfüllt, wenn die induzierte Ordnung auf Qa zwei Minimalpunkte hat. Sie ist auch erfüllt, wenn Qa drei Minimalpunkte hat und zwei davon nach unten einen gemeinsamen Punkt besitzen. Wähle jeweils einen globalen Minimalpunkt unter einer gemeinsamen Schranke und einen unter dem verbleibenden Minimum.

Die Rechnung stützt sich auf das Zyklenlemma `reaching_one_cycle` von [Qwert-ly](../OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean) und ist durch die [Profilrechnung von vavo](https://github.com/vavo/open-math-agents-submissions/blob/c424f09ca7789495389c3e2795be7c406cc03e91/research/dual-reset-2866/four.md) angeregt. Neu ist der direkte Ersatz der Distanzprofile durch Mengen erreichter unterer Schranken und die Beschränkung der endlichen Prüfung auf ein normiertes Bildpaar.

## Erreichbare untere Schranken

Nehmen wir an, die Behauptung sei falsch. Nenne einen Zustand z zu Zeit t erreichbar, wenn ein Wort mit höchstens t Buchstaben ganz Q nach oben in die Menge der Punkte über z bringt. Für t ≤ 6 und jede nichtleere Menge F solcher Punkte gilt

    |F| + M ≤ t + 1.

Dazu wähle einen kürzesten Weg von F in die Menge U der Maximalpunkte. Enthielte F einen Maximalpunkt, wäre das entsprechende Wort schon ein Reset. Für t ≤ n − 1 schließen wir das daher aus. Ein kürzester Weg der Länge ℓ ab F hat vor seinem Ende ℓ verschiedene Zustände außerhalb von U, darunter nur einen in F. Also gilt ℓ ≤ n + 1 − |F| − M. Kombination mit dem zum gewählten Startpunkt gehörigen Wort liefert n ≤ t + ℓ.

Sei Hₜ die Menge aller zu Zeit t erreichbaren **Zustände**, einschließlich solcher, die nicht minimal sind. Dann gilt

    |H₃| = 0,    |H₄| ≤ 1,    |H₅| ≤ 2,    |H₆| ≤ 3.

Hₜ ist nach unten abgeschlossen. Jeder Buchstabe schickt Hₜ in Hₜ₊₁. Für jeden Buchstaben b wählen wir zu jedem i ∈ L einen projizierten Nachfolger auf L unter ib. Beim Buchstaben a unterliegt diese Wahl der Zusatzbedingung, dass alle projizierten Bilder in {p,q} liegen. Ein projizierter Weg bleibt unter jedem tatsächlichen Weg ab einem größeren Startpunkt. Daher ist die Projektion stark zusammenhängend. Sie synchronisiert, weil der ursprüngliche Automat synchronisiert und man anschließend zu einem Minimalpunkt laufen kann. Der Beweis der vorausgesetzten Synchronisierbarkeit aus Aperiodizität und starkem Zusammenhang folgt durch Vereinigen einzelner Paare wie in der [Notiz zu Kongruenzen](Congruences.de.md).

Für ein projiziertes Wort der Länge t mit Einzelbild {i} gilt i ∈ Hₜ. Falls die Projektion einen Einzelpunkt nach höchstens vier Buchstaben erreicht, ist H₄ eine einelementige Menge aus L. Aus jedem echten nichtleeren Teil von L führt ein projizierter Buchstabe heraus. Deshalb enthält H₅ mindestens zwei und H₆ mindestens drei Minimalpunkte. Die obigen Schranken erzwingen, dass H₅ und H₆ **nur** Minimalpunkte enthalten. Jeder Buchstabe wirkt auf H₅ daher tatsächlich wie sein projizierter Nachfolger. Insbesondere dürfen zwei verschiedene nach spätestens fünf Buchstaben einzeln erreichte Punkte nicht vertauscht werden, sobald es ein Einzelbild nach höchstens vier Buchstaben gibt.

## Endliche Prüfung auf vier Punkten

Ein Teilalphabet scheidet aus, sobald es eine der folgenden drei Situationen erzeugt.

1. Ein Wort der Länge höchstens drei erreicht aus L eine einelementige Menge.
2. Zwei verschiedene Einzelbilder sind in höchstens vier Schritten erreichbar.
3. Ein Wort der Länge höchstens vier bringt L auf eine Teilmenge eines nichttrivialen projizierten Buchstabenzyklus. Der Gleichheitsfall bei vier Schritten ist wesentlich. Er folgt aus der [neuen Schrankenrechnung](Bounds.de.md) und dem Lean-Satz [Orbit.barrier](../Zyklus.lean).
Die stärkeren Aussagen über fünf Schritte und Vertauschungen bleiben mathematisch gültig. Für diese drei Regeln werden sie nicht benötigt.

Der projizierte Buchstabe a muss auf {p,q} die Identität sein. Sonst wäre a² konstant oder a enthielte nach dem ersten Schritt einen Zyklus, der das Bild abdeckt. Nenne die beiden anderen Minimalpunkte r,s. Vertausche nötigenfalls die Bezeichnungen p und q so, dass ra = p projiziert gilt. In der Reihenfolge p,q,r,s hat a dann genau eine der Bildlisten 0100 oder 0101.

Die Suche beginnt mit diesem einzelnen Buchstaben. Es genügt, aus einer noch abgeschlossenen Punktmenge herauszuführen oder aus einer bisher abgeschlossenen Familie unvereinigter Paare. Das erste Ziel ist notwendig für starken Zusammenhang, das zweite für Synchronisierbarkeit. Jede Überschreitung der drei Grenzen auf einem Teilalphabet gilt auch auf dem gesamten Alphabet. Es werden nur die 256 möglichen projizierten Abbildungen verwendet. Ein doppelt vorkommender Buchstabe liefert keine zusätzliche Möglichkeit.

Die [Zertifikaterzeugung](../tests/VierZertifikat.js) behält die Identität als Kandidaten und verwendet keine stillschweigenden Ausschlüsse früherer Zweige. Das erklärt den Unterschied zur vorbereitenden Suche. Für 0100 bleiben 38 mögliche einzelne Buchstaben und ein Suchknoten, für 0101 bleiben 42 und 37 Knoten. Die Beweise [TafelNull](../TafelNull.lean) und [TafelPaar](../TafelPaar.lean) prüfen zu jeder ausgeschlossenen Bildliste konkrete Wörter. Jeder verbleibende Knoten nennt einen Punkt- oder Paarschnitt und prüft alle möglichen Ausgänge. Die Schranken für ein tatsächliches Gegenbeispiel überträgt [VierOrbit.lean](../VierOrbit.lean). Der Anschluss an das Zielpaar steht in [VierPaar.lean](../VierPaar.lean).
