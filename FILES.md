# Recordings, movies and tables

Everything that you need to replay the games and check the proofs, except your own copies of the games. The programs in the `search` folders are not listed. None of these files contains bytes of a game. The headers of the MAME recordings (`.inp`) contain the
date and time of the recording.

To compare the hashes: `awk '$1 == "|" && $6 ~ /^[0-9a-f]+$/ && length($6) == 64 {print $6 "  " $2}' FILES.md | sha256sum -c -`

## Pac-Man

Recordings for MAME 0.289 (`.inp`) and inputs as plain files (`.inputs`, two bytes for each frame; `.gz`: compressed with gzip).

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| pac-man/recordings/pacman-one-coin-3379260.inputs.gz | 20839 | a8e19c7b2ee51d83ef5277d0a40aa1c0fc008f0585b833b8d327f978ab974570 | plain inputs, one coin, 3,379,260 points |
| pac-man/recordings/pacman-one-coin-control-3369460.inputs.gz | 20835 | 652b263e103bf3dad4f01aeaee09c5140822f9cf37e08ccce4489b534aa12bc7 | control of it, 3,369,460 points |
| pac-man/recordings/pacman-one-coin-control-3359660.inputs.gz | 20841 | 34205ef131a1617eebb1e8dfa5192baba6a02de10a59bb87bf96837a327019e5 | control of it, 3,359,660 points |
| pac-man/recordings/pacman-one-coin-control-3349860.inputs.gz | 20839 | ce85cd477941cbab84c636f0e96e0d8acb08ef08fce8058d18630862ce6c0dab | control of it, 3,349,860 points |
| pac-man/recordings/pacman-one-coin-control-3340060.inputs.gz | 20831 | d90b650dcd55f76c51b99d89cf837785533a96d779a97afc9898e9f72ab62a6b | control of it, 3,340,060 points |
| pac-man/recordings/pacman-one-coin-control-3330260.inputs.gz | 20831 | 80c1b4f57c8e0f3850850ac073f2632628080a22a08d5ddace0008963c1b0d5e | control of it, 3,330,260 points |
| pac-man/recordings/pacman-one-coin-control-3320460.inputs.gz | 20830 | 2af346f42495aebbc02e8b9d5d544aaf1cbf114ff24e9323c711e70b37cd04ad | control of it, 3,320,460 points |
| pac-man/recordings/pacman-one-coin-control-3310660.inputs.gz | 20831 | c48ae5a61dacd6f55265a337e224533b608c6baffdb2337a6b1bb5b95055370c | control of it, 3,310,660 points |
| pac-man/recordings/pacman-one-coin-control-3300860.inputs.gz | 20827 | c34aa3e9d5df02c2601ad2a2b09a8fa7e0ef81a4ceef3a18b8d31daafed0768d | control of it, 3,300,860 points |
| pac-man/recordings/pacman-one-coin-control-3291060.inputs.gz | 20827 | 68380668119e5e8e2908bcd057557bd38b093ee3020cffc557ac7d8488cd946e | control of it, 3,291,060 points |
| pac-man/recordings/pacman-one-coin-3368860.inputs.gz | 20546 | a7318d8ba964ad618dfcda5a2e153eba364fbd8c27bb0e4335caa6ca2c5385ae | plain inputs, an earlier game, one coin, 3,368,860 points |
| pac-man/recordings/pacman-one-coin-control-3359060.inputs.gz | 20544 | 27ef9cbb5bce0fb367b8ed2cd6088e50d0bd3470d800c2082bc6b0be2afda585 | control of it, 3,359,060 points |
| pac-man/recordings/pacman-one-coin-control-3349260.inputs.gz | 20546 | 9aede36d92ca118be6df153bc6f33a06421c16ab3470da176c1169c1e320c40c | control of it, 3,349,260 points |
| pac-man/recordings/pacman-one-coin-control-3339460.inputs.gz | 20542 | 6efc74a2646737652a24d5bdec927376935aec8f1288b692baa54f2091b03164 | control of it, 3,339,460 points |
| pac-man/recordings/pacman-one-coin-control-3329660.inputs.gz | 20528 | 9f9fa4e1d9a037f75a2d8f0bfb0d23b64dcae0b5bda0ee695133ee757b4ccc49 | control of it, 3,329,660 points |
| pac-man/recordings/pacman-one-coin-control-3319860.inputs.gz | 20531 | 406410b6c3c4d62b97a1f355a6e9410b3f0f0e8c530d478ff7676049ac9977b1 | control of it, 3,319,860 points |
| pac-man/recordings/pacman-one-coin-control-3310060.inputs.gz | 20530 | 5b67d8cb83e81255aa43a4571e34b97c4b74c575019fb33213cedb4453668d4a | control of it, 3,310,060 points |
| pac-man/recordings/pacman-one-coin-control-3300260.inputs.gz | 20530 | a6a7e71e133c7fa03efe764dfa2cb163f6d5fd3742953e30653032b57dee0184 | control of it, 3,300,260 points |
| pac-man/recordings/pacman-one-coin-3355660.inputs.gz | 20537 | 4d93c4119b7903389c2e2cd5a662a2e964f892c104ddd79d654826a8d8a9815c | plain inputs, an earlier game, one coin, 3,355,660 points |
| pac-man/recordings/pacman-one-coin-control-3345860.inputs.gz | 20538 | 91a4ede6a8f6831ccf2d3292239b78bc4dfec1d8bf23a665fb28550082ffd32c | control of it, 3,345,860 points |
| pac-man/recordings/pacman-one-coin-control-3336060.inputs.gz | 20537 | c1fe6da345ca3318655b0265cc15005c7cb8cdf3e9cc8566ea54def2c5b23016 | control of it, 3,336,060 points |
| pac-man/recordings/pacman-one-coin-control-3326260.inputs.gz | 20534 | 4c43076fb2844a726f7d7976aa57cc8f1080b3905efefb7fbac55f0b9184eb2d | control of it, 3,326,260 points |
| pac-man/recordings/pacman-one-coin-control-3316460.inputs.gz | 20534 | 4d97fabf5af7813e95e3fd5a3bedf7f7a591dc049794f99563b4ffb0aeb007fb | control of it, 3,316,460 points |
| pac-man/recordings/pacman-one-coin-control-3306660.inputs.gz | 20533 | b0cb2c42ca312b6847c1881ae260f316daa24ae2a49dd9003f24a895a6ce8cbc | control of it, 3,306,660 points |
| pac-man/recordings/pacman-one-coin-3350560.inputs.gz | 20273 | 21394b3694bbfde6a6ca99e95d2befad7a45700f3550ce5182d767f3e80086a7 | plain inputs, an earlier game, one coin, 3,350,560 points |
| pac-man/recordings/pacman-one-coin-control-3340760.inputs.gz | 20273 | 6e169c3631cb4a477cf7e99e867871345398798bb4bb59ae564d642ca87288b5 | control of it, 3,340,760 points |
| pac-man/recordings/pacman-one-coin-control-3330960.inputs.gz | 20270 | 1ac13437323a3c6db0c96fc0f7ea6f62dd95f79bffa1caf09289845bbfd06416 | control of it, 3,330,960 points |
| pac-man/recordings/pacman-one-coin-control-3321160.inputs.gz | 20271 | 67bcba3d787fb80ce70b031c5aeb18e5314fca50c77e032d2b97f5a502c726ae | control of it, 3,321,160 points |
| pac-man/recordings/pacman-one-coin-control-3311360.inputs.gz | 20270 | ec5b4f4207130cdc677ec72b324289c4fe61b72637f1880e3d074002c5d243c8 | control of it, 3,311,360 points |
| pac-man/recordings/pacman-one-coin-control-3301560.inputs.gz | 20269 | 880911310993e453f2d3f2601a5f3bbc389342c01318f14a204f6c8e7f11af14 | control of it, 3,301,560 points |
| pac-man/recordings/pacman-one-coin-3337960.inputs.gz | 19050 | 348889e532d0075a2f0d8cfbf60a54309e05366fca6999add0c94bd85c6e1bc8 | plain inputs, one coin, 3,337,960 points |
| pac-man/recordings/pacman-one-coin-3337960.inp | 8628100 | 25e27174f89d09b8e359561e9476b63a89244be5bbda5e560ff9df388cfc8353 | recording by MAME of the same game |
| pac-man/recordings/pacman-one-coin-control-3328160.inputs.gz | 19050 | 75ad5b8b3dc9ea8977b2d52310c421996665cfde190ba31e09aecd246ef3a49d | its control |
| pac-man/recordings/pacman-one-coin-3335360.inputs.gz | 19231 | afbc1faf2029b72be0cf6c869441c6de648c606f68b177cd6cd9e21468712618 | plain inputs, one coin, 3,335,360 points |
| pac-man/recordings/pacman-one-coin-short.inputs.gz | 2538 | e9cb503074fdeeda1605b10e084366f5557315927a4a39d0e6ea6b77730679d0 | the same up to its wrong addition |
| pac-man/recordings/pacman-one-coin-control-3325560.inputs.gz | 19231 | 690872611a2bdc958b7ebbbc3a182b46fc85c9ab5c3b2ca75cd106b14d2d62f1 | its control |
| pac-man/recordings/pacman-one-coin-perfect-3333360.inputs.gz | 18664 | deefa12c40df153bd6fe3aa7dbe248b66dc6d2ab22b4b7309da28dc608bd464c | the perfect game |
| pac-man/recordings/pacman-3340670.inp | 8665616 | c31ac124a29cc60422f439df52085384e2448c6cfe262ad8f10ed7bae74d1146 | recording |
| pac-man/recordings/pacman-3340670.inputs | 2089514 | 9b39b9db0c1323aed67ec5af1edafbcea0e11666a193f6cf5ecca2fb9aae698f | plain inputs |
| pac-man/recordings/pacman-3350500.inp | 8639857 | 15aa2cd644aa530bd9010d0a6b20470d77c775de3ba82807d9f49ecdac7f5ccd | recording |
| pac-man/recordings/pacman-3350500.inputs | 2090366 | 29866933f92a5fbc805fb94046c9b60585c4e56109da5a134addef8dcf44258c | plain inputs |
| pac-man/recordings/pacman-minus-10000.inp | 300688 | 9b8064ed936e8361cdb592a861bd1e6631f5941d9469f8270670000f72101547 | recording |
| pac-man/recordings/pacman-minus-10000.inputs | 72350 | 0aba97203bc41d7ed0926709b0fe9fb8c99888fd9fec729bd804a637f2db1c40 | plain inputs |
| pac-man/recordings/pacman-plus-9800.inp | 322692 | 8c93ecc6ada2fd94c0bcbf7274e7c67230900efffb537e9db3e7cb87c785ae97 | recording |
| pac-man/recordings/pacman-plus-9800.inputs | 77510 | ecfda269fe50cc55ee86d286bb7eca61321a8bf175b049ac4a43f1d98f2566ab | plain inputs |
| pac-man/search/sources/level2.mov | 26366 | 8c736f5e4fde6ca197b75efa288ad7cbfa36fab3e1a25f255a629d28c00160f9 | plain inputs, two bytes for each frame: the play from which level 2 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level9.mov | 108974 | 324cd5def8c7d6404ac9f649e5b1665b41e0e461aa2780139d4e560b35e92db1 | plain inputs, two bytes for each frame: the play from which level 9 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level12.mov | 146846 | 9db16a983b6f248a519ea5eec39578011712515633ae0073941ba91b3f6a91fe | plain inputs, two bytes for each frame: the play from which level 12 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level13.mov | 152318 | eaa0278fc8d64b232d37224c48b52ef5f82b3f3d174b09a77c428fa1f44ec762 | plain inputs, two bytes for each frame: the play from which level 13 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level14.mov | 181610 | 473a6cdf6b031aa1cb13ce5847c8a09c15cb0cb7d272348f67a9eaf0cd802962 | plain inputs, two bytes for each frame: the play from which level 14 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level15.mov | 181406 | 7ffeb5944058b03f46a60738a5efa6629ee2d6cc804fb74fef1ca0b279e547d8 | plain inputs, two bytes for each frame: the play from which level 15 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level16.mov | 194042 | d84bdbf160bb6a3e3e550439712d45de9ebdf20778538c399414bdefeb2f0716 | plain inputs, two bytes for each frame: the play from which level 16 of the game with 3,379,260 points is taken |
| pac-man/search/sources/level18.mov | 211430 | 72ddbc9512887a88b4a707b1eee354464ee35a1e4ddd71398847bcbaeee8ef1b | plain inputs, two bytes for each frame: the play from which level 18 of the game with 3,379,260 points is taken |
| pac-man/score-jump.gif | 915220 | 354d410b182634c18275a1ad9b07f18ea88b4f96b867b984aef6d1610fbd136b | a short clip, not needed for a replay: the nine wrong additions of the game with 3,379,260 points, one after the other, by MAME's snapshot function, with captions; it stops for a moment before and after each jump |

## Pac-Man, a fast perfect game

The perfect game in 3:08:31, for MAME 0.289.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| pac-man-fastest/pacman-perfect-3h08m31s.inputs.gz | 11760 | 9304f5e5189fcd9bd72fb390acfb59c97bc0720fc909525a32a43fdd4891c357 | plain inputs, two bytes for each frame, one coin, 3,333,360 points |
| pac-man-fastest/pacman.cfg | 177 | 68889e6a98d0f6d4f0e3e7f4d6164d35e3f9cb64e6608589ea25b72c93ffebf5 | settings for MAME: the switches |
| pac-man-fastest/check.lua | 3629 | 6f1dccdee36536bc5c0956622979b7baa336b918a4070d1a870e2561b79d000c | gives the inputs to MAME and prints levels, score, lives and time |

## Pac-Man, a level that a person could play

The game with 3,337,380 points, its control and the practice kit, for MAME 0.289.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| pac-man-joystick/recordings/pacman-joystick-3337380.inputs.gz | 18776 | bc9800410144a36ded7bcf9a70d2ebb42891e105e2ec088df6dc608c401264ef | plain inputs, two bytes for each frame, one coin, 3,337,380 points |
| pac-man-joystick/recordings/pacman-joystick-control-3327580.inputs.gz | 18776 | 6bbb80bce9994219421495cd9b124b1c1d3ce75905cfa50a8a4a87830a44e8ce | the control: coin and start button one frame later, 3,327,580 points |
| pac-man-joystick/check.lua | 4401 | a7bf775817f7defab76f55ff20d1c97bfbc813345d292f5b42a3208cd04b96cd | gives the inputs to MAME and prints the score on level 9, at the end, and every change that the rules do not explain |
| pac-man-joystick/practice/pushes.txt | 1416 | 3b9e2823c1d25585660cf09db8d2f7d541da990a19e180720983088162301f0d | the 84 pushes: number, direction, first and last frame |
| pac-man-joystick/practice/practice.lua | 8639 | 65782786916d53a7322e581be1ab2f30da1548acf87db1b0801ad8ffeccb407e | the practice kit: moves the joystick where the player does not, and reports every try |
| pac-man-joystick/practice/make_starts.lua | 3740 | 380b8b0f989a1be37e0d61d9935a58731f64c3bdea10bf78e07a8c70563f019b | makes the starting points of the kit on the PC of the reader |
| pac-man-joystick/practice/to-level-9-coin-808.inputs.gz | 2353 | ad60ed7ce31f7e1fa56993e2565b748692dc4e66c03118c0781794b3da81d7e3 | plain inputs from power-on to level 9, with the coin in input 808 |
| pac-man-joystick/practice/to-level-9-coin-813.inputs.gz | 2353 | 081378421be4ec2efcfc86e74acfd47f7552a40cac53b00ed980711fb2c54984 | plain inputs from power-on to level 9, with the coin in input 813 |
| pac-man-joystick/practice/to-level-9-coin-815.inputs.gz | 2353 | 59ba1c2d92e4c6d7aa2509ba7ce8d6bfadd507991df7b108d818c08f4e550ab3 | plain inputs from power-on to level 9, with the coin in input 815 |
| pac-man-joystick/practice/to-level-9-coin-816.inputs.gz | 2353 | 45ce61bf8656b609fa5fde6236cdf271bc55c651b74a0047bf16223b188c4cac | plain inputs from power-on to level 9, with the coin in input 816 |

## Pac-Man, in our model of the real board

Inputs as plain files, two bytes for each picture from the end of the reset, packed with gzip ([the format](pac-man-board/DETAILS.md#for-a-replayer)). They are for our model in `pac-man-board`, not for MAME. The checksums of the programs are in `pac-man-board/SHA256SUMS`.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| pac-man-board/recordings/recording-a-3337680.inputs.gz | 24106 | e04db1963ee0d81fc3a3710f7f9824e4d3a42e1f0bdfd8b428d936a00d0f1559 | recording A, 3,337,680 points in the model if the tunnel byte is never 1B |
| pac-man-board/recordings/control-3327880.inputs.gz | 24101 | c5d2ddf0d1eff0ba6d719b6d41f469b826ae11e7181e0f7c613e87b7c0c07867 | the control of A: coin five pictures later, 3,327,880 points |
| pac-man-board/recordings/recording-b-3337680.inputs.gz | 24108 | 2f27b1fee617f5a867663f6c03123f302451226f0788e15bd60b16776d6f4095 | recording B, 3,337,680 points in the model if the tunnel byte is always 1B |

## Castlevania

Movies for BizHawk 2.11.1, core NesHawk, two controllers, with empty frames at the end. Frames 1 to 9,000 are the work of eien86, sharkface and Challenger, see [THIRD_PARTY.md](THIRD_PARTY.md).

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| castlevania/recordings/ending.bk2 | 3177 | 28a4bf6ec474fcc94748677487e0ffc96cbafb35b07a915383d2978be11b8013 | the way to the ending; the last button is in frame 9,377; 15,377 frames |
| castlevania/recordings/control.bk2 | 3216 | 3a36a32c098eb68c1f81d6e56c68d573acf7bcc78abed8de93a2d8a478007edd | its control: without Up on controller 1 in frame 9,377; no ending |
| castlevania/ending.png | 9877 | 0e6f90a20706d58d8ce8b629d3d1ef0db7575f0f24b02c4d963a344b4d01fef5 | four pictures by BizHawk from ending.bk2, frames 9,376, 9,379, 9,700 and 13,300; not needed for a replay |

## Castlevania III

Movies for BizHawk 2.11.1, core NesHawk, two controllers, with empty frames at the end. All buttons are ours.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| castlevania-3/recordings/ending.bk2 | 9391 | 1d5da416f68c8235d9a90927b32833f53058b344e1fb7e3c350072f73055a256 | from a new game to the ending; the last button is in frame 25,948; 35,948 frames |
| castlevania-3/recordings/control.bk2 | 9432 | 8b47bd40d46a7d7b399b26e6a2011ad0e0d90efec5ea63fa867212151a81b256 | its control: without Up on controller 2 in frame 25,948; no ending |
| castlevania-3/recordings/ending-both.bk2 | 10113 | ee727871159e0d0cbf1d528c7af90f4a63b815b6c2daf88677f2830fcc4d9ed6 | the second recording: from a new game to the ending; the last button is in frame 26,346; 36,346 frames; works in Mesen 2.1.1 too |
| castlevania-3/recordings/control-both.bk2 | 10154 | d865d37ee32705ce3bf2392d80cb67f6381a4324bc08e484812e10a1b612c83a | its control: without Up on controller 2 in frame 26,346; no ending |
| castlevania-3/ending.png | 18937 | 720ec67618fd88722b6f26864fd3b9dd455e61246cb01eb570a64939e91ef2e1 | four pictures by BizHawk from ending.bk2, frames 20,820, 25,946, 26,098 and 34,573; not needed for a replay |

## Super C

Movies for BizHawk 2.11.1, core NesHawk, two controllers, with empty frames at the end.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| super-c/recordings/credits.bk2 | 4589 | b40e86490aa0f719120ac89d81c7a78a640fe1be786ab4bad93d86c31a9a7679 | the credits; the last button is in frame 4,802; 10,400 frames |
| super-c/recordings/credits-control.bk2 | 4642 | af84d8a3f6c0e970acffe8aa5a123ccddc63dff8a0459d0381809972feaa907c | its control: without Select on controller 2 in frame 4,799; no credits |
| super-c/recordings/text.bk2 | 5636 | 6493aa834d65742c22cd6a4cfb13d8f159796947ac30a11056fe27522e91677e | our program, then the credits; the last button is in frame 5,113; 10,400 frames |
| super-c/recordings/text-control.bk2 | 5700 | 1ebcce015dfe01b5b4a9874aa9690e6c656a8941404f8f60f765e257ed8ba87d | its control: Left as well on controller 2 in frame 5,089; SUPER E in place of SUPER C |
| super-c/own-program.txt | 5203 | 94301e0655eb586931654a4bdddab946f932bd8eaaaa0416734c6d029e9bda13 | the loader and our program with comments; not needed for a replay |
| super-c/text.png | 12163 | f544800b65fcf149a4d700dbc1869ac3b780a83a43203589eab9fcd959531288 | four pictures by BizHawk from text.bk2, frames 4,790, 5,070, 5,420 and 5,920; not needed for a replay |
| super-c/credits.png | 12948 | d4f69aae37003152a8f7c2dcfa5528c1f4b0490b8683ff2fdb9a2e1629c16606 | four pictures by BizHawk from credits.bk2, frames 4,790, 4,794, 5,100 and 7,700; not needed for a replay |

## Contra

Movies for BizHawk 2.11.1, core NesHawk, two controllers, with empty frames at the end; `mesen.sh` plays them in Mesen 2.1.1.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| contra/recordings/ending.bk2 | 5314 | 9e0d0b579d564f853441fb9c1ed24f2a657032bae97bcfdfc9d822d169ffe107 | from the first level to the ending; the last button is in frame 3,486; 10,987 frames |
| contra/recordings/control-shot.bk2 | 5343 | 3baee2588aad74aa252ba06bbb4f5097433181dff53bddc645f6c6d2b6fda8c6 | a control: without B on controller 1 in frame 3,486, the last shot; no ending |
| contra/recordings/control-byte.bk2 | 5356 | d4eb2f28968dee9cb1ffb3e8f4da046340ef62151dec450d6997980e1456e528 | a control: without B on controller 1 in frame 2,799, so that one of the five bytes is wrong; no ending |
| contra/ending.png | 9217 | c45cf0084b8954bb54def70c037031ad3612b06f79f4cc9f0de85199af99fbbe | four pictures by BizHawk from ending.bk2, frames 2,626, 3,486, 3,800 and 5,000; not needed for a replay |

## Tempest

The controls for MAME 0.289, set `tempest1`: plain text, packed with gzip, one line of two characters for each frame ([the format](tempest/README.md#see-it-yourself)).

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| tempest/recordings/tempest-1.inputs.gz | 8708 | 9970f82616cebc8e2085973b7335c12270cd4df0a9a82293ce10ec91d2e60e5f | recording 1, 47,404 frames |
| tempest/recordings/tempest-2.inputs.gz | 8815 | 3a4cee4a7658d6505cbb082db23de01725de480f5bdc4873b6209c68068e868d | recording 2, 47,683 frames; the first 45,951 are the same |
| tempest/programs.txt | 4075 | 21d585c6b36d36e9cff0543686ed96ccce76ca9594b4a1590e5280ec9a46ade7 | the four programs with comments; not needed for a replay |
| tempest/text.png | 6026 | ab9b05d42a78581259f84056d5adf8f959384c9f57129ba63605c01411935ed5 | the text, cut out of a picture by MAME; not needed for a replay |
| tempest/spikes.png | 79338 | 773e89e4aaa33d7624f2f67ef639444c7a55ca6a8a5c7c7779827f7803b8d093 | the spikes before they run, from a picture by MAME; the nine numbers around it were added |

## Dragster

Certificates: tables that the proof reads. `tools/gen_cert.py` makes them again.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| dragster/Dragster/Cert/P0.lean | 348578 | 9691c355bafbff222ea0f7c6c08115d0b88f2a070bdd3cbac75b9d47736d2580 | the bound |
| dragster/Dragster/Cert/P1.lean | 341801 | f187b9e3dfaf5f1f706f5d55bc2c15e4be30609d2339c45b7ec66b104f0d62de | the bound |
| dragster/Dragster/Cert/P2.lean | 345568 | 624c62525a8accdc07d022ccd3a0361fa1a729424bd38167b055b17ecb21582e | the bound |
| dragster/Dragster/Cert/P3.lean | 346831 | a3e4f440dd62e944a63e486ee422f27e61bd60e6af5fb8efc78bb9d2dbe94acd | the bound |
| dragster/Dragster/Cert/P4.lean | 340244 | d8da6530c9f1fd0eedac0b987df6750c4d44e3bc78018b20039a37906732921e | the bound |
| dragster/Dragster/Cert/P5.lean | 338319 | 6d5ce037ea25cb649b774d0af5f2b16fe1f352865aef461b5762b5097e35f0d2 | the bound |
| dragster/Dragster/Cert/P6.lean | 355161 | cd1d4264a56ddcce526db4f2114bec6bebf5d3afc881ce8cd39527ba0cdb5c67 | the bound |
| dragster/Dragster/Cert/P7.lean | 356542 | b7ed997228861261d802ed92d1204d6280a0ad04db32eb1cda241e1a733ed156 | the bound |
| dragster/Dragster/Cert/Q4.lean | 735080 | 45c0eb94316ad20d090f7d99cc7a1f4e54519697bc7ee54f6d0795cb989a46f9 | the bound |
| dragster/Dragster/Cert/Q5.lean | 756381 | 2293aba64109e190253d2927117f9e8bb73ff7101fa2118baa064936577e5762 | the bound |

## Game Boy Tetris

The proof reads them.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| gameboy-tetris/movies/tetris-loop.gbfm | 1286224 | ceefb592693e56a4105fa7c6a90a197564f8b62e09ae51c410590da7ed05a61c | the list of buttons |
| gameboy-tetris/tables/edges.txt | 93810 | d1dc8b48dba7410954b838479fffdf09f35852c9c49efecf92ab40a9f3dc9b9c | waiting times, input phases and changes of the divider, measured by running the game |
| gameboy-tetris/tables/cover.txt | 157017 | 4f409787db8fd50881f667b20c1e40cf63e1f3c7fbc26a4c4411ad07dc5e4ed3 | which two resets serve each divider value |

## Donkey Kong 22-6

Recordings for MAME 0.289. The proof does not use them. It makes its tables from your own ROM, so they are not in this repository.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| donkey-kong-22-6/recording/power-on_22-6_seven.inp | 2055736 | bb74fe5a7d5a8a0250962f7e8e7a84de39f34e4dca1d69997ad3f27769953fea | recording |
| donkey-kong-22-6/recording/power-on_22-6_seven_second.inp | 2047954 | 03361a0ebcfe6a4b1aa1e607fddc8b18a5b218b519206d0b52bd2ce23767717a | recording |

## Donkey Kong, the first screen

The game with 3,002,800 points, for MAME 0.289.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| donkey-kong-score/movies/score_3m.in | 1291028 | 3b3723764e4ba1b6159b9db3591a20d0001b3db198305e0cf27061d3979e733f | plain inputs, two bytes for each frame |
| donkey-kong-score/movies/score_3m_awards.txt | 168813 | 6dc922bcb8af08bf54ea60515a70268d2a2a238abf0e6a51295accf0c1f33a21 | MAME's log of every award: frame, hundreds of points, score in memory before it |
| donkey-kong-score/loop/movies/loop_a.in.xz | 184820 | 68c6bf5870e2339de68ff6be836f9dfeadb99d028b0aebfa6cfeb2d094772c05 | for our model of the board, not for MAME: plain inputs from power-on, the last 589,824 frames are the round |
| donkey-kong-score/loop/movies/loop_b.in.xz | 184500 | fc9713a51c64926151dbefe3f4e316ba559822bab230215e3405ce0c80235b92 | the same, found with other random numbers |
| donkey-kong-score/loop/proof/start.txt | 332571 | 9cadce6e78225c4231e3986ee709cd82530f6753b2a1aa0c0a09b67cbe5d8ba0 | for the simpler model of the Lean proof: the way to the round, one letter for each frame |
| donkey-kong-score/loop/proof/lap.txt | 594432 | d845686c9f3212e985e4ed11aa5e350a17aedc44da8bc119a976a3e97ab60101 | the same: the round |

## Punch-Out!!

A movie for BizHawk, built on the work of McHazard, see [THIRD_PARTY.md](THIRD_PARTY.md).

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| punch-out/movies/punch-out-real-time.bk2 | 38168 | 8a5b3bdb3aef81e193c0f79cf3217a6cc9a24497bc3032b173cc17583e4944c6 | the list of buttons |

## Punch-Out!!, the fight against Tyson

What the two runs of the search printed. The data files themselves come from the game and are not here.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| punch-out-tyson/results/p4all.log | 6392 | 4ffe2b09265d07280d8a99ba01ee207908ecf33f82b6066d366c5194e149655a | first run (cells left over from before the bell changed): all situations and all counts |
| punch-out-tyson/results/p4.log | 16551 | 080f5b39261c59edc9c7ef77fd6ea5d12260b3e12d1423337886d6145474f51d | first run: the search for a fight that ends by clock frame 2,382 |
| punch-out-tyson/results/p4_c3.log | 1287 | de610104d44d6b380bd6a5bccfdf8bd316c3d01e47ed4eba2cd7929c0b632403 | first run: asked for an end by 2,383, which it finds |
| punch-out-tyson/results/runall.log | 7922 | da96e1df80ae70753dd541448ef7296a48e2f18c18000d8eecc959fc0b60be16 | second run (plain password bell, with the published files only): all situations and all counts |
| punch-out-tyson/results/run.log | 18229 | c0f34a7dde0a7cd7427adaacc6131d61fa1f7a33952b728cd5d665c09ddef06e | second run: the output of `tools/repeat.sh`, with the search |
| punch-out-tyson/results/run.sums | 1915 | 52076f488caa691ec281e01dd4d5ebce40c8d4ca1da33629c47af709fbef0611 | second run: number of records and checksums of its data files |

## Barnstorming

The two movies that reach the bounds. The proof uses them in the form of `Barn/Movies.lean`, which `tools/movies.py` makes from the `.input` files.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| barnstorming/runs/igt912.bk2 | 1322 | 0e396d4498abff2c70f445ad3cb274f5478449319185a2c92a6133b5b617bd10 | movie for BizHawk |
| barnstorming/runs/igt912.input | 18386 | dd61252fdd30e9d1e8979b8035f7b6de7ea0ec24dce2a500d1d7022b02a0c841 | its input log |
| barnstorming/runs/igt912.txt | 5262 | b74c0081bd598547b1adeaa6d7f806e5e8ed886280d3c9f008a2de4c40fcc52f | plain list |
| barnstorming/runs/short913.bk2 | 1303 | de7da2388a1a899f62ab61e10451c435ae2d7a99fc10a5c1fccc0066f881d95c | movie for BizHawk |
| barnstorming/runs/short913.input | 17693 | 3ed07a6d5904e6eaaf2ecc2b6926cc526b9bcabc16dbaabc3b20c799ae493827 | its input log |
| barnstorming/runs/short913.txt | 5060 | 726bcea5c1ce925698d1763e66e0cdab6193c7c7d00ae94bc456ede6e5795acf | plain list |

## Pole Position

The game with 68,612.28 points, for MAME 0.289.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| pole-position/controls.txt | 248699 | 8f57042ff5640b84210e445ab2ffba5e84c265c4419a8b88f7df2e98c71f49eb | wheel, gas, brake, lever and coin, one line for each change |
| pole-position/model.txt | 269261 | 56179898b613a0038055b724d448f07861e118a97a1ce23321b0655528481685 | what our model predicts for every tick |
| pole-position/cfg/poleposa2.cfg | 559 | 3144b1e6328835b848c5feacffaf56ccc52ec36516422ecff79f1ba6a43a6d31 | settings for MAME: switches and the kind of lever |
| pole-position/end-screen.png | 3129 | 272f7623f11e36bb4937e66c2f2711f46f0d53c6b9df3ceccc6b9be01f016c78 | the last screen in MAME |

## NES Tetris

The proof reads it.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| nes-tetris/movies/nes-tetris-loop.bin.gz | 2636989 | dd1ccc50370517cbfdcfb62a75f71a424c66d3f8d1ccb47ff576b6b9a926be9e | the list of buttons, compressed |

For the theorem about all starts. Our emulator made them by running the game; `nes-tetris/tools/make_starts.sh` makes them again from your ROM. They hold numbers of starts and button presses.

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| nes-tetris/starts/states1.txt | 3228 | f05912288a6ca0dc02158301756b13d874a16bf1a47acb02699a22850bdbbc2a | one start for each of 350 states |
| nes-tetris/starts/states2.txt | 1456 | e6a5f550e9647ecd1e9afe0547dfa7e584c2ff347f00462dd265f911312cde01 | one start for each of 90 states |
| nes-tetris/starts/walks.tar.gz | 10258 | d3e3017e8337b51ceab1609239a86b756a9cc3a0137023862972565b9518a490 | buttons: 90 walks through the menus |

Not used by a proof:

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| nes-tetris/movies/nes-tetris-console.bin.gz | 15001 | 6bf918ecdb1d0086c9c8c49c1b1a2fceabddd74d1110cad91250c23d455512a3 | the short movie for a console, tested in emulators only |
