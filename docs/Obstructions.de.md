# Notwendige Struktur eines kleinsten Gegenbeispiels

Der Vierpunktsatz in [Vierer.lean](../Vierer.lean) baut auf der Reduktion nach Vergleichskomponenten von Qwert-ly, [R1](../OMAReductions/R_sync_aperiodic_strong_n_1_R1.lean), auf. Die Idee der Kosten bis zum Erreichen einer gemeinsamen Schranke verwandt mit der Profilzählung von winsid96, [R1.H3.R1](https://github.com/lefttosolve2/open-math-agents/pull/398386), wird hier auf eine Menge frei wählbarer Zielblöcke angewandt. Die beiden Zählungen nutzen unterschiedliche Größen. Hier werden die Blöcke nach den Kosten in der jeweils günstigeren Richtung gezählt. Das vorliegende Argument ist eine notwendige Bedingung, kein Beweis von B2.

Ein Gegenbeispiel zu [Volkov B2](https://arxiv.org/pdf/2508.15655#page=12) habe unter allen Gegenbeispielen die kleinste Zustandszahl n. Das Alphabet darf beliebig endlich sein. Dann ist n ≥ 2. Ein kurzes Wort hat Länge höchstens n − 1. Außer der Minimalität genügt für die folgenden Aussagen die Annahme, dass jeder echte Quotient auf c Zuständen ein Resetwort der Länge höchstens c − 1 besitzt. Das folgt hier aus der Minimalität, denn starke Erreichbarkeit und Aperiodizität gehen auf Quotienten über.

## 1. Kongruenzen

Sei E irgendeine Kongruenz außer der Gleichheit, π die Projektion auf ihre c < n Blöcke und u ein Resetwort des Quotienten mit |u| ≤ c − 1.

* Kein Block kann ein einzelner Zustand sein. Andernfalls schicke den Landeblock von u im Quotienten zur Menge aller Einzelblöcke. Der kürzeste Weg hat höchstens so viele Schritte, wie es Blöcke mit mindestens zwei Elementen gibt. Deren Zahl beträgt höchstens n − c, da von jedem solchen Block nach Auswahl eines Vertreters noch ein Zustand übrig ist. Das ergäbe ein kurzes Resetwort.
* Insbesondere ist 2c ≤ n. Für kein Wort w mit |w| ≤ n − c kann die Wirkung auf **jedem** E-Block konstant sein. Sonst setzte uw zurück. Damit unterscheidet auch u selbst mindestens ein E-Paar.
* Es gibt genau ein Atom, das heißt eine minimale Kongruenz oberhalb der Gleichheit. Denn für jede zweite nichttriviale Kongruenz D mit d Blöcken ist der Schnitt mit E nichttrivial. Ein Resetwort v des zweiten Quotienten mit |v| ≤ d − 1 liefert ein Wort uv, dessen gesamtes Bild in einer Klasse des Schnitts liegt. Bei trivialem Schnitt wäre uv ein Resetwort der Länge höchstens c + d − 2 ≤ n − 2. Wähle nun ein Atom E. Der Schnitt mit jeder anderen nichttrivialen Kongruenz muss dann E sein. Also ist E in jeder solchen Kongruenz enthalten.

In der Terminologie der universellen Algebra wäre der Automat als unäre Algebra subdirekt irreduzibel.

## 2. Zählen der Blöcke mit Extremum

Sei E eine Kongruenz außer der Gleichheit mit c Blöcken und R irgendeine stabile partielle Ordnung, die nur E-äquivalente Punkte vergleicht. Jeder Block enthalte mindestens einen Minimalpunkt und einen Maximalpunkt, wie es bei einer endlichen nichtleeren Ordnung immer der Fall ist. Die Anzahl sämtlicher Minimalpunkte sei m, die der Maximalpunkte M. Schreibe l für die Zahl der Blöcke mit kleinstem Element und h für die Zahl der Blöcke mit größtem Element.

Ein Block ohne größtes Element hat mindestens zwei Maximalpunkte. Daher gelten M + h ≥ 2c und dual m + l ≥ 2c.

Falls h ≥ l und h > 0, erreiche nach u in höchstens c − h Schritten einen Block mit größtem Element. Den größten Punkt schicke in höchstens n − m Schritten auf einen Minimalpunkt. Die Länge ist höchstens

    (c − 1) + (c − h) + (n − m) ≤ n − 1 + l − h ≤ n − 1.

Die andere Richtung ist dual. Also gilt h = l = 0 und m,M ≥ 2c. Insbesondere liegen in jedem Block wenigstens zwei Minimalpunkte und wenigstens zwei Maximalpunkte. Ein isolierter Punkt kann zugleich minimal und maximal sein. Bei zusammenhängenden Blöcken mit wenigstens zwei Punkten fallen diese Mengen nicht zusammen und sind sogar disjunkt.

## 3. Gemeinsame Schranken in kurzen Wörtern

Ein Block B sei in t Schritten erreichbar unter einer Schranke, wenn es ein Wort v mit |v| ≤ t und einen Punkt z mit Bv ⊆ ↓z oder Bv ⊆ ↑z gibt. Sowohl die Richtung als auch v und z dürfen von B abhängen. Der Punkt z muss nicht in Bv liegen.

Sei G irgendeine nichtleere Menge solcher Blöcke, g = |G|. Nach u erreicht ein Weg der Länge höchstens c − g einen Block in G. Von dort aus braucht man höchstens t Schritte zu einer Schranke und höchstens n − min(m,M) Schritte von der Schranke zu einem entgegengesetzten Extremum. Weil die Gesamtlänge mindestens n sein muss, folgt die Einschränkung

    g + min(m,M) + 1 ≤ 2c + t.

Setze d = min(m,M) − 2c ≥ 0. Für jedes t sind daher höchstens max(0,t − d − 1) Blöcke in t Schritten unter einer Schranke erreichbar. Ordnet man die minimalen Kosten der Blöcke aufsteigend, ist die i-te Zahl mindestens i + d + 1 für i = 1,…,c. Die Formulierung als Mengenabschätzung benötigt keine Definition eines unendlichen Abstands.

**Folgen.** Für keinen Block ergibt schon ein Buchstabe ein nach oben oder unten beschränktes Bild. Mindestens ein Block braucht mehr als min(m,M) − c Schritte. Ist E das Atom und R eine nichttriviale stabile Ordnung innerhalb E, so ist nach [Atomordnung.lean](../Atomordnung.lean) jeder Block zusammenhängend. Also enthält das Bild jedes einzelnen Blocks unter jedem Buchstaben ein Vierertupel x ≤ y ≥ z ≤ w mit x,z und y,w jeweils unvergleichbar. Alle vier Punkte sind verschieden. Insbesondere besteht jeder Block aus mindestens vier Punkten und 4c ≤ n.
