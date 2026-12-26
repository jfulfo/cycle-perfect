Pac-Man, level 9: practice for the wrong addition that brings 9,800 points too many, with the joystick alone

You need MAME 0.289, no other version, and your own ROM set pacman.zip.
Factory setting, 3 lives. No game and no saved state is in this folder.

START
Open practice.bat in an editor and change the two lines with MAME and ROMS. Then start it with a double click and choose:

1  watch the machine           it does everything, and the glitch always comes. 55 seconds.
2  the exact push, quick       BEST FOR PRACTICE. The machine plays, you do only the exact push and the last one. The exact push comes after 3.5 seconds.
3  the exact push, whole level the same from the start of the level. The exact push comes after 47 seconds.
4  the last 10 seconds         you do everything. Pac-Man is running left. Your first push is DOWN, within 2 seconds.
5  the whole level             you do everything. Hold RIGHT already during READY! The route is in ROUTE.md, one folder up.

The first start makes the starting points on your PC: MAME plays our recording five times up to level 9, without a window and as fast as it can,
and saves there. That takes half a minute to a minute, and only once. They are in the folder "made". To make them again, delete that folder.
Linux or macOS, or a shell on Windows: practice.sh does the same.

THE EXACT PUSH: DOWN (push 81)
Pac-Man runs up into the wall and stands there for about 8 frames, an eighth of a second. Push DOWN when the orange ghost is on the spot where
Pac-Man starts the level. Only one frame is right, 1/60 of a second.
A countdown 3, 2, 1 helps, half a second between the numbers. Push where the 0 would be. HELP=0 in practice.bat turns it off.

THE LAST PUSH: RIGHT (push 84)
Two seconds later Pac-Man runs down to the energizer in the corner. Push RIGHT 1 to 14 frames before it and hold it.
In 2 and 3 the machine does the two pushes in between, right and down.

AFTER EVERY TRY
The window says how many frames you were too early or too late and what the score did. It is also written to made/results.txt.
The next try starts by itself after 5 seconds. If you leave the route, the try ends early.

HOW OFTEN IT COMES
Even with all pushes right the glitch comes only sometimes: about 17 of 100 times when the whole level is played, and about 1 in 4 in "quick".
It depends on tiny differences in time that nobody can see. So practise "exact". The rest is luck.

GOOD TO KNOW
- Screen and keyboard can add a delay. If you are always late by the same number of frames, push that much earlier.
- Keys: the arrow keys, or what you set in MAME's menu (Tab).
- The scripts only read the game's memory. They move the joystick while the starting points are made and in 1, 2 and 3.
