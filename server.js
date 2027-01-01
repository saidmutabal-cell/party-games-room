// خادم الألعاب الجماعية — Node.js بدون أي اعتماديات خارجية
// غرفة واحدة برابط واحد، حتى 8 لاعبين. الألعاب: أسئلة ثقافية، فئات، صور، إكس أو، شطرنج
const http = require("http");
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
const { MCQ, WRITTEN, CATEGORY_LETTERS_AR, CATEGORY_LETTERS_EN, CATEGORIES_AR, CATEGORIES_EN, PICTURES, FOOTBALL_PICTURES, CARS, FLAGS, FOOTBALL_MCQ, FOOTBALL_WRITTEN, VALID_PLANT_AR, VALID_OBJECT_AR, VALID_PLANT_EN, VALID_OBJECT_EN, CELEBRITIES, ANIME_TITLES, SERIES_LIST, BRANDS, PROVERBS, RELIGIOUS, COUNTRIES_Q, RIDDLES, MATH_Q, PS_GAMES, ANIMALS, LANDMARKS, MAPS, MOVIES, FOODS, SPORTS_Q, QUOTES, ARAB_SERIES, CARTOONS, HANG_WORDS, TRUEFALSE, TYPE_AR, TYPE_EN, ODD_GROUPS, IMPOSTOR, WORDS_AR, WORDS_EN, THEMES } = require("./questions");
const isOman = s => /عمان|مسقط|صلالة|نزوى|صحار|oman|muscat|salalah|nizwa|sohar/i.test((s.q||"")+" "+(s.qEn||""));
function catValid(catIdx, letter, val, lang){ // تحقق صارم للنبات والجماد: يجب أن تكون الكلمة في القاموس، لا يكفي الحرف الأول
  if(!val)return false;
  if(lang==="en"){const dict=catIdx===2?VALID_PLANT_EN:catIdx===3?VALID_OBJECT_EN:null;
    if(!dict)return true;
    const list=dict[letter]||[];return list.some(w=>normalize(val)===normalize(w));}
  const dict=catIdx===2?VALID_PLANT_AR:catIdx===3?VALID_OBJECT_AR:null;
  if(!dict)return true;
  const list=dict[normLetter(letter)]||[];return matchAny(val,list);
}

const PORT = process.env.PORT || 3000;
const MAX_PLAYERS = 12;
const TIME = { mcq: 10, written: 10, categories: 10, picture: 10 };
const RESULTS_MS = 3000;

// ---------- أدوات ----------
function shuffle(a){a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;}
function normalize(s){if(!s)return"";return String(s).trim().toLowerCase().replace(/[٠-٩]/g,d=>"0123456789"["٠١٢٣٤٥٦٧٨٩".indexOf(d)]).replace(/[۰-۹]/g,d=>"0123456789"["۰۱۲۳۴۵۶۷۸۹".indexOf(d)]).replace(/[\u064B-\u0652\u0640]/g,"").replace(/[أإآ]/g,"ا").replace(/ة/g,"ه").replace(/ى/g,"ي").replace(/ؤ/g,"و").replace(/ئ/g,"ي").replace(/\s+/g," ");}
function stripAl(s){return s.startsWith("ال")?s.slice(2):s;}
function lev(a,b){const m=a.length,n=b.length;if(Math.abs(m-n)>2)return 3;const d=Array.from({length:m+1},(_,i)=>[i,...Array(n).fill(0)]);for(let j=0;j<=n;j++)d[0][j]=j;for(let i=1;i<=m;i++)for(let j=1;j<=n;j++)d[i][j]=Math.min(d[i-1][j]+1,d[i][j-1]+1,d[i-1][j-1]+(a[i-1]===b[j-1]?0:1));return d[m][n];}
function fuzzyEq(g,n){if(g===n)return true;if(n.length>=4&&lev(g,n)<=1)return true;if(n.length>=7&&lev(g,n)<=2)return true;return false;}
function matchAny(given,list){const g=normalize(given),gs=stripAl(g);return list.some(a=>{const n=normalize(a),ns=stripAl(n);return fuzzyEq(g,n)||fuzzyEq(gs,n)||fuzzyEq(g,ns)||fuzzyEq(gs,ns);});}
function firstLetter(s){return stripAl(normalize(s)).charAt(0);}
const LETTER_NORM={"أ":"ا","إ":"ا","آ":"ا","ة":"ه","ى":"ي"};
const normLetter=l=>String(LETTER_NORM[l]||l).replace(/ـ/g,"");

function send(res,code,obj){res.writeHead(code,{"Content-Type":"application/json; charset=utf-8"});return res.end(JSON.stringify(obj));}
function readBody(req){return new Promise(resolve=>{let d="";req.on("data",c=>{d+=c;if(d.length>1e5)req.destroy();});req.on("end",()=>{try{resolve(JSON.parse(d||"{}"));}catch{resolve({});}});});}

function createRoom(roomName){
// ---------- حالة الغرفة ----------
let players=[]; // {id,token,name,lang,score}
let phase="lobby"; // lobby | round | results | board | finished
let game=null; // quiz | categories | pictures | ttt | chess
let rounds=[], roundIdx=-1, roundStartedAt=0, answers=new Map(), lastResults=null, doubleRound=false;
let timers=[]; let usedQuestions=new Set();
let ttt=null, chess=null, arcade=null, uno=null, imp=null, wg=null, mem=null, hg=null, tr=null;
// تصويت المضيف وتصويت اللعبة: اللاعبون يختارون المضيف واللعبة بالأصوات
const GAMES=["quiz","categories","arabseries","cartoons","hangman","visualmem","truefalse","typerace","pictures","football","flags","cars","celebrities","anime","series","brands","proverbs","religious","countries","animals","landmarks","maps","movies","foods","sports","quotes","oddone","riddles","math","maze","snake","runner","reaction","taprace","dice","wordguess","memory","uno","psgames","ttt","chess"];
let hostId=null, hostVotes=new Map(), gameVotes=new Map(), joinSeq=0;
let settings={rounds:10,time:10}, RC=10, skipVotes=new Set(), champs=[], tour=null, reactions=[], lastGame=null, gameStartScores=new Map(), teamsOn=false, teamCount=2;
let introGame=null, introEndsAt=0;
const TEAM_IDS=["red","blue","green","yellow"];
const BADGE_IDS=["fire","bolt","champ","sniper","hostking"];
function awardBadge(p,id){if(!p.badges)p.badges=[];if(!p.badges.includes(id))p.badges.push(id);}
const NO_TEAM_GAMES=new Set(["ttt","chess","uno"]);

function clearTimers(){timers.forEach(clearTimeout);timers=[];}
function later(fn,ms){timers.push(setTimeout(fn,ms));}
function pickFresh(pool,prefix,count){let avail=pool.map((_,i)=>i).filter(i=>!usedQuestions.has(prefix+i));if(avail.length<count){pool.forEach((_,i)=>usedQuestions.delete(prefix+i));avail=pool.map((_,i)=>i);}const picked=shuffle(avail).slice(0,count);picked.forEach(i=>usedQuestions.add(prefix+i));return picked;}

// ---------- بناء الجولات ----------
function pickCapped(pool,prefix,count,capFn,maxCap){ // اختيار جديد مع سقف لعدد أسئلة فئة معينة (تخفيف أسئلة عُمان)
  let avail=pool.map((_,i)=>i).filter(i=>!usedQuestions.has(prefix+i));
  if(avail.length<count){pool.forEach((_,i)=>usedQuestions.delete(prefix+i));avail=pool.map((_,i)=>i);}
  const capped=shuffle(avail.filter(i=>capFn(pool[i]))).slice(0,maxCap);
  const rest=shuffle(avail.filter(i=>!capFn(pool[i])&&!capped.includes(i))).slice(0,count-capped.length);
  const picked=shuffle(capped.concat(rest)).slice(0,count);
  picked.forEach(i=>usedQuestions.add(prefix+i));return picked;
}
function mcqRound(s){const order=shuffle([0,1,2,3]);
  return {type:"mcq",q:s.q,qEn:s.qEn,options:order.map(i=>s.options[i]),optionsEn:order.map(i=>s.optionsEn[i]),correct:order.indexOf(s.answer)};}
function writtenRound(s){return {type:"written",q:s.q,qEn:s.qEn,accepted:s.answers,acceptedEn:s.answersEn};}
function writtenToMcq(pool,i){const others=shuffle(pool.map((_,j)=>j).filter(j=>j!==i)).slice(0,3);
  const opts=shuffle([i,...others]);const it=pool[i];
  return {type:"mcq",q:it.q,qEn:it.qEn,options:opts.map(j=>pool[j].answers[0]),optionsEn:opts.map(j=>pool[j].answersEn[0]),correct:opts.indexOf(i)};}
function picMcqRounds(pool,prefix,count,qAr,qEn){const idx=pickFresh(pool,prefix,Math.min(count,pool.length));
  return idx.map(i=>{const others=shuffle(pool.map((_,j)=>j).filter(j=>j!==i)).slice(0,3);
    const opts=shuffle([i,...others]);
    return {type:"mcq",img:pool[i].img,q:qAr,qEn,options:opts.map(j=>pool[j].name),optionsEn:opts.map(j=>pool[j].nameEn),correct:opts.indexOf(i)};});}
function buildQuizRounds(){ // كلها اختيار من متعدد: 5 من بنك الاختيارات + 5 محوّلة من الكتابية، وسؤال عُمان واحد كحد أقصى من كل نوع
  const mi=pickCapped(MCQ,"m",Math.ceil(RC/2),isOman,1), wi=pickCapped(WRITTEN,"w",Math.floor(RC/2),isOman,1);
  return shuffle([...mi.map(i=>mcqRound(MCQ[i])),...wi.map(i=>writtenToMcq(WRITTEN,i))]);
}
function buildFootballRounds(){return picMcqRounds(FOOTBALL_PICTURES,"fp",RC,"من هذا اللاعب؟","Who is this player?");}
const MAKE_POOL={"GMC":[["جمس أكاديا","GMC Acadia"],["جمس هامر","GMC Hummer EV"],["جمس تيرين","GMC Terrain"]],"Cadillac":[["كاديلاك CT5","Cadillac CT5"],["كاديلاك XT5","Cadillac XT5"],["كاديلاك ليريك","Cadillac Lyriq"]],"Range Rover":[["رينج روفر إيفوك","Range Rover Evoque"],["رينج روفر فيلار","Range Rover Velar"],["رينج روفر سبورت","Range Rover Sport"]],"Lexus":[["لكزس RX","Lexus RX"],["لكزس IS","Lexus IS"],["لكزس NX","Lexus NX"]],"Dodge":[["دودج فايبر","Dodge Viper"],["دودج جورني","Dodge Journey"],["دودج نيون","Dodge Neon"]],"Jeep":[["جيب كومباس","Jeep Compass"],["جيب جلاديتور","Jeep Gladiator"],["جيب رينيجيد","Jeep Renegade"]],"Honda":[["هوندا سيتي","Honda City"],["هوندا CR-V","Honda CR-V"],["هوندا بايلوت","Honda Pilot"]],"BMW":[["بي إم دبليو M3","BMW M3"],["بي إم دبليو M5","BMW M5"],["بي إم دبليو X6","BMW X6"]],"Mazda":[["مازدا 3","Mazda 3"],["مازدا CX-9","Mazda CX-9"],["مازدا CX-30","Mazda CX-30"]],"Lamborghini":[["لامبورغيني أفنتادور","Lamborghini Aventador"],["لامبورغيني ريفويلتو","Lamborghini Revuelto"],["لامبورغيني جالاردو","Lamborghini Gallardo"]],"McLaren":[["مكلارين 570S","McLaren 570S"],["مكلارين P1","McLaren P1"],["مكلارين أرتورا","McLaren Artura"]],"Suzuki":[["سوزوكي سويفت","Suzuki Swift"],["سوزوكي فيتارا","Suzuki Vitara"],["سوزوكي بالينو","Suzuki Baleno"]],"Mitsubishi":[["ميتسوبيشي لانسر","Mitsubishi Lancer"],["ميتسوبيشي إكليبس كروس","Mitsubishi Eclipse Cross"],["ميتسوبيشي أتراج","Mitsubishi Attrage"]],"Isuzu":[["ايسوزو MU-X","Isuzu MU-X"],["ايسوزو تروبر","Isuzu Trooper"],["ايسوزو جيجا","Isuzu Giga"]],"Volkswagen":[["فولكس واجن تيجوان","Volkswagen Tiguan"],["فولكس واجن باسات","Volkswagen Passat"],["فولكس واجن طوارق","Volkswagen Touareg"]],"Audi":[["أودي A4","Audi A4"],["أودي Q5","Audi Q5"],["أودي A8","Audi A8"]],"Genesis":[["جينيسيس G70","Genesis G70"],["جينيسيس GV70","Genesis GV70"],["جينيسيس GV80","Genesis GV80"]],"Lincoln":[["لينكون أفياتور","Lincoln Aviator"],["لينكون كورسير","Lincoln Corsair"],["لينكون نوتيلوس","Lincoln Nautilus"]],"Ram":[["رام 2500","Ram 2500"],["رام TRX","Ram TRX"],["رام 3500","Ram 3500"]],"Land Rover":[["لاند روفر ديسكفري","Land Rover Discovery"],["لاند روفر فريلاندر","Land Rover Freelander"],["لاند روفر LR4","Land Rover LR4"]],"Bentley":[["بنتلي بنتايجا","Bentley Bentayga"],["بنتلي فلاينج سبير","Bentley Flying Spur"],["بنتلي مولسان","Bentley Mulsanne"]],"Rolls-Royce":[["رولز رويس فانتوم","Rolls-Royce Phantom"],["رولز رويس كولينان","Rolls-Royce Cullinan"],["رولز رويس داون","Rolls-Royce Dawn"]],"Ferrari":[["فيراري SF90","Ferrari SF90"],["فيراري بوروسانجوي","Ferrari Purosangue"],["فيراري 296","Ferrari 296 GTB"]],"Aston Martin":[["أستون مارتن فانتاج","Aston Martin Vantage"],["أستون مارتن DB11","Aston Martin DB11"],["أستون مارتن DBS","Aston Martin DBS"]],"KG":[["سانج يونج ريكستون","KG Rexton"],["سانج يونج تيفولي","KG Tivoli"],["سانج يونج موسو","KG Musso"]],"Haval":[["هافال H6","Haval H6"],["هافال دارجو","Haval Dargo"],["هافال H9","Haval H9"]],"MG":[["إم جي ZS","MG ZS"],["إم جي HS","MG HS"],["إم جي RX5","MG RX5"]],"Changan":[["شانجان CS75","Changan CS75"],["شانجان يوني تي","Changan UNI-T"],["شانجان إيدو","Changan Eado"]]};
function carMake(en){for(const mk of ["Range Rover","Land Rover","Aston Martin","Rolls-Royce"])if(en.startsWith(mk))return mk;return en.split(" ")[0];}
function buildCarRounds(){const idx=pickFresh(CARS,"car",RC);
  return idx.map(i=>{const item=CARS[i];const mk=carMake(item.nameEn);
    const opts=[{ar:item.name,en:item.nameEn}];
    shuffle(CARS.filter((c,j)=>j!==i&&carMake(c.nameEn)===mk)).slice(0,3).forEach(c=>opts.push({ar:c.name,en:c.nameEn}));
    if(opts.length<4)for(const [ar,en] of shuffle([...(MAKE_POOL[mk]||[])])){if(opts.length>=4)break;if(!opts.some(o=>o.en===en))opts.push({ar,en});}
    if(opts.length<4)for(const c of shuffle(CARS.filter((c,j)=>j!==i))){if(opts.length>=4)break;if(!opts.some(o=>o.en===c.nameEn))opts.push({ar:c.name,en:c.nameEn});}
    const sh=shuffle(opts);
    return {type:"mcq",img:item.img,q:"ما هذه السيارة؟",qEn:"What car is this?",options:sh.map(o=>o.ar),optionsEn:sh.map(o=>o.en),correct:sh.findIndex(o=>o.en===item.nameEn)};});}
function buildCelebRounds(){return picMcqRounds(CELEBRITIES,"ce",RC,"من هذا المشهور؟","Who is this celebrity?");}
function buildAnimeRounds(){return picMcqRounds(ANIME_TITLES,"an",RC,"ما اسم هذا الأنمي؟","What is the name of this anime?");}
function buildSeriesRounds(){return picMcqRounds(SERIES_LIST,"tv",RC,"ما اسم هذا المسلسل؟","What is the name of this series?");}
function buildBrandRounds(){return picMcqRounds(BRANDS,"br",RC,"ما هذه العلامة التجارية؟","Which brand is this logo?");}
function mcqBankRounds(pool,prefix){const idx=pickFresh(pool,prefix,RC);return idx.map(i=>mcqRound(pool[i]));}
const SIM_AR={"ب":"ت","ت":"ث","ث":"ت","ج":"ح","ح":"خ","خ":"ج","د":"ذ","ذ":"د","ر":"ز","ز":"ر","س":"ش","ش":"س","ص":"ض","ض":"ص","ط":"ظ","ظ":"ط","ع":"غ","غ":"ع","ف":"ق","ق":"ف","ك":"ق","م":"ن","ن":"م","ه":"ة","ة":"ه","ل":"ن","ي":"ب","و":"ؤ"};
const SIM_EN={a:"e",e:"a",i:"y",y:"i",o:"u",u:"o",s:"z",z:"s",c:"k",k:"c",g:"j",j:"g",t:"d",d:"t",b:"p",p:"b",m:"n",n:"m",r:"l",l:"r",f:"v",v:"f"};
function mutateOnce(t,sim){const words=t.split(" ").filter(w=>w.length>0);if(!words.length)return t;
  const strat=Math.floor(Math.random()*5);
  const di=t.search(/[0-9\u0660-\u0669]/);
  if(strat===0&&di>=0){const ch=t[di];const west="0123456789";const east="\u0660\u0661\u0662\u0663\u0664\u0665\u0666\u0667\u0668\u0669";let r=null;
    if(west.includes(ch))r=west[(parseInt(ch)+1)%10];else if(east.includes(ch))r=east[(east.indexOf(ch)+1)%10];
    if(r&&r!==ch)return t.slice(0,di)+r+t.slice(di+1);}
  let wi=0;words.forEach((w,i)=>{if(w.length>words[wi].length)wi=i;});
  const w=words[wi];if(w.length<2)return t;
  const pos=1+Math.floor(Math.random()*(w.length-1));const ch=w[pos];let nw=null;
  if(strat<=1){const rp=sim[ch]||sim[ch.toLowerCase()];if(rp)nw=w.slice(0,pos)+(ch===ch.toUpperCase()&&rp.length===1?rp.toUpperCase():rp)+w.slice(pos+1);}
  if(!nw&&strat===2){const p=Math.floor(Math.random()*(w.length-1));if(w[p]!==w[p+1])nw=w.slice(0,p)+w[p+1]+w[p]+w.slice(p+2);}
  if(!nw&&strat===3)nw=w.slice(0,pos)+w.slice(pos+1);
  if(!nw)nw=w.slice(0,pos)+ch+w.slice(pos);
  words[wi]=nw;return words.join(" ");}
function genMutations(t,sim){const out=[];let g=0;
  while(out.length<3&&g++<90){const m=mutateOnce(t,sim);if(m!==t&&!out.includes(m))out.push(m);}
  let k=2;while(out.length<3){const m=t+" "+k++;if(!out.includes(m))out.push(m);}
  return out;}
function decoyOptions(item){const aM=genMutations(item.name,SIM_AR),eM=genMutations(item.nameEn,SIM_EN);
  const pairs=[{ar:item.name,en:item.nameEn}];
  for(let k=0;k<3;k++)pairs.push({ar:aM[k],en:eM[k]});
  const sh=shuffle(pairs);
  return {options:sh.map(o=>o.ar),optionsEn:sh.map(o=>o.en),correct:sh.findIndex(o=>o.ar===item.name)};}
function buildPsRounds(){return picMcqRounds(PS_GAMES,"ps",RC,"ما اسم هذه اللعبة؟","What is the name of this game?");}
function writtenBankRounds(pool,prefix){const idx=pickFresh(pool,prefix,RC);return idx.map(i=>writtenRound(pool[i]));}
function buildRiddleRounds(){const idx=pickFresh(RIDDLES,"rd",RC);return idx.map(i=>writtenToMcq(RIDDLES,i));}
function mathMcqRound(s){const c=parseFloat(s.answers[0]);const cand=[c+1,c-1,c+2,c-2,c+10,c-10,c*2,Math.max(0,Math.round(c/2))];const ds=[];
  for(const v of shuffle(cand)){if(ds.length>=3)break;if(isFinite(v)&&v!==c&&v>=0&&!ds.includes(v))ds.push(v);}
  let extra=3;while(ds.length<3){if(!ds.includes(c+extra)&&c+extra!==c)ds.push(c+extra);extra++;}
  const opts=shuffle([c,...ds]);
  return {type:"mcq",q:s.q,qEn:s.qEn,options:opts.map(String),optionsEn:opts.map(String),correct:opts.indexOf(c)};}
function buildMathRounds(){const idx=pickFresh(MATH_Q,"mt",RC);return idx.map(i=>mathMcqRound(MATH_Q[i]));}
function buildMovieRounds(){return picMcqRounds(MOVIES,"mv",RC,"ما اسم هذا الفيلم؟","What is the name of this movie?");}
function buildThemeRounds(){const idx=pickFresh(THEMES,"th",10);
  return idx.map(i=>{const item=THEMES[i];const others=shuffle(THEMES.map((_,j)=>j).filter(j=>j!==i)).slice(0,3);
    const opts=shuffle([i,...others]);
    return {type:"mcq",q:"هذا اللحن بأسلوب بداية أي مسلسل؟",qEn:"This tune is in the style of which series intro?",options:opts.map(j=>THEMES[j].name),optionsEn:opts.map(j=>THEMES[j].nameEn),correct:opts.indexOf(i),notes:item.notes,bpm:item.bpm,wave:item.wave};});}
function buildOddRounds(n){const rounds=[];const used=new Set();
  for(let r=0;r<RC;r++){let gi=Math.floor(Math.random()*ODD_GROUPS.length);let tries=0;
    while(used.has(gi)&&tries<20){gi=Math.floor(Math.random()*ODD_GROUPS.length);tries++;}
    used.add(gi);const g=ODD_GROUPS[gi];
    const idxs=shuffle(g.w.map((_,i)=>i)).slice(0,n);
    rounds.push({type:"mcq",odd:true,q:"اختر كلمة — الفائز من يختار الكلمة الأقل اختياراً بين اللاعبين",qEn:"Pick a word — the least-picked word wins",options:idxs.map(i=>g.w[i]),optionsEn:idxs.map(i=>g.wEn[i]),correct:-1});}
  return rounds;}
function buildFlagRounds(){
  const idx=pickFresh(FLAGS,"fl",RC);
  return idx.map(i=>{const c=FLAGS[i];const others=shuffle(FLAGS.map((_,k)=>k).filter(k=>k!==i)).slice(0,3);
    const opts=shuffle([i,...others]);const pos=opts.indexOf(i);
    return {type:"mcq",img:"https://flagcdn.com/w640/"+c.code+".png",q:"لأي دولة هذا العلم؟",qEn:"Which country does this flag belong to?",options:opts.map(k=>FLAGS[k].name),optionsEn:opts.map(k=>FLAGS[k].nameEn),correct:pos};});
}
const NAMES_AR={"أ":["أحمد","أمل","أسامة","أروى","أيمن"],"ب":["باسم","بسمة","بدر","بلال","بيان"],"ت":["تامر","تالا","تيم","تسنيم","تركي"],"ث":["ثامر","ثريا","ثابت","ثائر"],"ج":["جاسم","جنى","جواد","جمانة"],"ح":["حمد","حصة","حسن","حلا"],"خ":["خالد","خلود","خليل","خولة"],"د":["دينا","دانة","دارين","ديمة"],"ر":["راشد","ريم","روان","راكان"],"ز":["زيد","زينة","زكريا","زهرة"],"س":["سعيد","سارة","سالم","سلمى"],"ش":["شما","شوق","شادي","شهد"],"ص":["صالح","صفاء","صقر","صباح"],"ط":["طارق","طيف","طلال","طه"],"ع":["عبدالله","عائشة","علي","عمر"],"غ":["غانم","غلا","غادة","غيث"],"ف":["فهد","فاطمة","فيصل","فارس"],"ق":["قاسم","قمر","قصي","قيس"],"ك":["كريم","كوثر","كاظم","كاملة"],"ل":["ليلى","لطيفة","ليث","لمى"],"م":["محمد","مريم","ماجد","منى"],"ن":["ناصر","نورة","نواف","ندى"],"ه":["هاني","هدى","هيثم","هلا"],"و":["وليد","وفاء","وائل","وضحى"]};
const NAMES_EN={"A":["Adam","Alice","Andrew","Anna"],"B":["Brian","Bella","Benjamin","Barbara"],"C":["Carlos","Chloe","Chris","Catherine"],"D":["David","Diana","Daniel","Daisy"],"E":["Emma","Ethan","Eric","Elena"],"F":["Frank","Fiona","Felix","Fatima"],"G":["George","Grace","Gabriel","Gina"],"H":["Henry","Hannah","Hugo","Helen"],"J":["James","Julia","John","Jessica"],"K":["Kevin","Kate","Karl","Kelly"],"L":["Liam","Lily","Lucas","Laura"],"M":["Michael","Mary","Mark","Mia"],"N":["Noah","Nora","Nathan","Nina"],"P":["Peter","Paula","Paul","Priya"],"R":["Ryan","Rosa","Robert","Rachel"],"S":["Sam","Sara","Steve","Sofia"],"T":["Tom","Tina","Tony","Tara"],"W":["William","Wendy","Walter","Wanda"]};
function nameOpts(pool,letter){const good=shuffle([...(pool[letter]||[])]).slice(0,2);
  const keys=Object.keys(pool).filter(k=>k!==letter);const bad=[];
  let guard=0;while(bad.length<2&&guard++<60){const k=keys[Math.floor(Math.random()*keys.length)];const n=pool[k][Math.floor(Math.random()*pool[k].length)];if(!bad.includes(n)&&!good.includes(n))bad.push(n);}
  return shuffle([...good,...bad]);}
function buildCategoryRounds(){
  const liA=pickFresh(CATEGORY_LETTERS_AR,"LA",Math.min(RC,10)), liE=pickFresh(CATEGORY_LETTERS_EN,"LE",Math.min(RC,10));
  return liA.map((idx,i)=>{const L=CATEGORY_LETTERS_AR[idx],LE=CATEGORY_LETTERS_EN[liE[i]];
    return {type:"categories",letter:L,letterEn:LE};});
}
function buildPictureRounds(){return picMcqRounds(PICTURES,"p",RC,"من هذه الشخصية؟","Who is this character?");}

function publicRound(lang,pid){
  if(roundIdx<0||roundIdx>=rounds.length)return null;
  const r=rounds[roundIdx], en=lang==="en";
  const base={number:roundIdx+1,total:rounds.length,type:r.type,endsAt:roundStartedAt+roundSecs()*1000,limitSec:roundSecs(),skipCount:skipVotes.size,skipNeed:Math.floor(players.length/2)+1,yourSkip:pid?skipVotes.has(pid):false,double:doubleRound};
  if(r.type==="mcq"){const vmShow=r.grid&&(Date.now()-roundStartedAt<5000);return{...base,q:en?r.qEn:r.q,options:vmShow?[]:(en?r.optionsEn:r.options),img:r.img||null,notes:r.notes||null,bpm:r.bpm||null,wave:r.wave||null,grid:vmShow?r.grid:null};}
  if(r.type==="written")return{...base,q:en?r.qEn:r.q};
  if(r.type==="picture")return{...base,svg:r.svg,img:r.img};
  return{...base,letter:en?r.letterEn:r.letter,categories:en?CATEGORIES_EN:CATEGORIES_AR};
}

function roundSecs(){if(game==="categories")return 20;if(game==="truefalse")return 3;if(game==="visualmem")return settings.time+5;return settings.time;}
function startRound(i){
  roundIdx=i;answers=new Map();skipVotes=new Set();phase="round";roundStartedAt=Date.now();clearTimers();
  doubleRound=i>0&&Math.random()<0.25;
  later(closeRound,roundSecs()*1000+300);
}

function onGameFinished(){
  players.forEach(p=>{const d=p.score-(gameStartScores.get(p.id)||0);if(game&&d>0)p.gameStats[game]=(p.gameStats[game]||0)+d;});
  const deltas=players.map(p=>({p,d:p.score-(gameStartScores.get(p.id)||0)})).sort((a,b)=>b.d-a.d);
  if(deltas.length&&deltas[0].d>0)champs.push({game,winner:deltas[0].p.name,avatar:deltas[0].p.avatar||"",points:deltas[0].d});
  if(champs.length>20)champs=champs.slice(-20);
  if(tour&&tour.active){
    if(tour.idx<tour.queue.length-1){tour.idx++;const nx=tour.queue[tour.idx];
      later(()=>{if(phase==="finished")startGame(nx);},6000);}
    else{tour.active=false;tour.done=true;}
  }
  { const ce=players.filter(p=>(p.cardsEarned||0)>=2).sort((a,b)=>(b.cardsEarned||0)-(a.cardsEarned||0));
    if(ce.length&&(!ce[1]||ce[0].cardsEarned>ce[1].cardsEarned))awardBadge(ce[0],"sniper"); }
  if(tour&&tour.done){const top=[...players].sort((a,b)=>b.score-a.score)[0];if(top)awardBadge(top,"champ");}
}
function startGame(g){
  if(teamsOn&&NO_TEAM_GAMES.has(g))return "هذه اللعبة لا تُلعب بنظام الفرق";
  if(g==="oddone"&&players.length<3)return "needs 3 players";
  if((g==="uno"||g==="ttt"||g==="chess")&&players.length<2)return "needs 2 players";
  if(!GAMES.includes(g))return "bad game";
  phase="intro";introGame=g;introEndsAt=Date.now()+5000;clearTimers();
  later(()=>{if(phase==="intro"&&introGame===g)beginGame(g);},5000);
  return null;
}
function beginGame(g){
  if(teamsOn&&NO_TEAM_GAMES.has(g))return "هذه اللعبة لا تُلعب بنظام الفرق";
  RC=settings.rounds;lastGame=g;gameStartScores=new Map(players.map(p=>[p.id,p.score]));
  players.forEach(p=>{p.streak=0;p.wrong=0;p.cardsEarned=0;p.stAns=0;p.stCor=0;p.stBest=null;if(!p.powers)p.powers=[];if(p.powers.length<1){p.powers.push(Math.random()<0.5?"x2":"steal");p.cardsEarned++;}});
  {const hp=players.find(x=>x.id===hostId);if(hp){hp.hostGames=(hp.hostGames||0)+1;if(hp.hostGames>=5)awardBadge(hp,"hostking");}}
  if(g==="quiz"){rounds=buildQuizRounds();game="quiz";lastResults=null;startRound(0);}
  else if(g==="categories"){rounds=buildCategoryRounds();game="categories";lastResults=null;startRound(0);}
  else if(g==="arabseries"){rounds=picMcqRounds(ARAB_SERIES,"as",RC,"ما اسم هذا المسلسل العربي؟","What is this Arabic series?");game="arabseries";lastResults=null;startRound(0);}
  else if(g==="pictures"){rounds=buildPictureRounds();game="pictures";lastResults=null;startRound(0);}
  else if(g==="football"){rounds=buildFootballRounds();game="football";lastResults=null;startRound(0);}
  else if(g==="flags"){rounds=buildFlagRounds();game="flags";lastResults=null;startRound(0);}
  else if(g==="cars"){rounds=buildCarRounds();game="cars";lastResults=null;startRound(0);}
  else if(g==="celebrities"){rounds=buildCelebRounds();game="celebrities";lastResults=null;startRound(0);}
  else if(g==="anime"){rounds=buildAnimeRounds();game="anime";lastResults=null;startRound(0);}
  else if(g==="series"){rounds=buildSeriesRounds();game="series";lastResults=null;startRound(0);}
  else if(g==="brands"){rounds=buildBrandRounds();game="brands";lastResults=null;startRound(0);}
  else if(g==="proverbs"){rounds=mcqBankRounds(PROVERBS,"pv");game="proverbs";lastResults=null;startRound(0);}
  else if(g==="religious"){rounds=mcqBankRounds(RELIGIOUS,"rl");game="religious";lastResults=null;startRound(0);}
  else if(g==="countries"){rounds=mcqBankRounds(COUNTRIES_Q,"ct");game="countries";lastResults=null;startRound(0);}
  else if(g==="animals"){rounds=mcqBankRounds(ANIMALS,"am");game="animals";lastResults=null;startRound(0);}
  else if(g==="riddles"){rounds=buildRiddleRounds();game="riddles";lastResults=null;startRound(0);}
  else if(g==="math"){rounds=buildMathRounds();game="math";lastResults=null;startRound(0);}
  else if(g==="psgames"){rounds=buildPsRounds();game="psgames";lastResults=null;startRound(0);}
  else if(g==="landmarks"){rounds=picMcqRounds(LANDMARKS,"lm",RC,"في أي مدينة يقع هذا المعلم؟","In which city is this landmark?");game="landmarks";lastResults=null;startRound(0);}
  else if(g==="maps"){rounds=picMcqRounds(MAPS,"map",RC,"ما هذه الدولة؟","Which country is this?");game="maps";lastResults=null;startRound(0);}
  else if(g==="movies"){rounds=buildMovieRounds();game="movies";lastResults=null;startRound(0);}
  else if(g==="foods"){rounds=picMcqRounds(FOODS,"fd",RC,"ما اسم هذه الأكلة؟","What is this dish called?");game="foods";lastResults=null;startRound(0);}
  else if(g==="sports"){rounds=mcqBankRounds(SPORTS_Q,"sp");game="sports";lastResults=null;startRound(0);}
  else if(g==="quotes"){rounds=mcqBankRounds(QUOTES,"qt");game="quotes";lastResults=null;startRound(0);}
  else if(g==="oddone"){if(players.length<3)return "needs 3 players";rounds=buildOddRounds(players.length);game="oddone";lastResults=null;startRound(0);}
  else if(g==="maze"||g==="snake"||g==="runner"||g==="reaction"||g==="taprace"||g==="dice"){startArcade(g);}
  else if(g==="wordguess"){startWordGuess();}
  else if(g==="cartoons"){rounds=picMcqRounds(CARTOONS,"ct",RC,"ما اسم هذا الكرتون؟","What is this cartoon?");game="cartoons";lastResults=null;startRound(0);}
  else if(g==="hangman"){startHangman();}
  else if(g==="visualmem"){rounds=buildVisualRounds();game="visualmem";lastResults=null;startRound(0);}
  else if(g==="truefalse"){rounds=buildTrueFalseRounds();game="truefalse";lastResults=null;startRound(0);}
  else if(g==="typerace"){startTyperace();}
  else if(g==="memory"){startMemory();}
  else if(g==="uno"){if(players.length<2)return "needs 2 players";startUno();}
  else if(g==="ttt"){if(players.length<2)return "needs 2 players";startTTT();}
  else if(g==="chess"){if(players.length<2)return "needs 2 players";startChess();}
  else return "bad game";
  return null;
}
function closeRound(){
  if(phase!=="round")return;
  clearTimers();
  const scoreBefore=new Map(players.map(p=>[p.id,p.score]));
  const r=rounds[roundIdx],limitMs=roundSecs()*1000,perPlayer=[];
  if(r.odd){
    const counts={};players.forEach(p=>{const a=answers.get(p.id);if(a)counts[a.payload]=(counts[a.payload]||0)+1;});
    const picked=Object.keys(counts);const allSame=picked.length<=1;
    const minCount=picked.length?Math.min(...picked.map(k=>counts[k])):0;
    const winWords=picked.filter(k=>counts[k]===minCount);
    players.forEach(p=>{const a=answers.get(p.id);let pts=0,win=false,given=null;
      if(a){given=p.lang==="en"?r.optionsEn[a.payload]:r.options[a.payload];
        if(!allSame&&counts[a.payload]===minCount){win=true;pts=Math.round(300/minCount);}}
      p.score+=pts;perPlayer.push({name:p.name,given,correct:win,points:pts});});
    lastResults={round:roundIdx+1,type:r.type,correctAr:allSame?"الكل اختار نفس الكلمة":winWords.map(k=>r.options[k]).join("، "),
      correctEn:allSame?"Everyone picked the same word":winWords.map(k=>r.optionsEn[k]).join(", "),perPlayer};
  } else if(r.type==="mcq"||r.type==="written"||r.type==="picture"){
    players.forEach(p=>{
      const a=answers.get(p.id);let correct=false,pts=0,given=null;
      if(a){given=a.payload;
        correct=r.type==="mcq"?a.payload===r.correct:matchAny(a.payload,p.lang==="en"?r.acceptedEn:r.accepted)||matchAny(a.payload,r.accepted);
        if(correct){const el=Math.min(a.at-roundStartedAt,limitMs);pts=500+Math.round(500*(1-el/limitMs));}}
      p.score+=pts;perPlayer.push({name:p.name,given,correct,points:pts});
    });
    lastResults={round:roundIdx+1,type:r.type,correctAr:r.type==="mcq"?r.options[r.correct]:(r.type==="picture"?r.correctAr:r.accepted[0]),
      correctEn:r.type==="mcq"?r.optionsEn[r.correct]:(r.type==="picture"?r.correctEn:r.acceptedEn[0]),perPlayer};
  } else { // categories
    const catsAr=CATEGORIES_AR;
    const catOk=(p,ci,val)=>{if(!val)return false;const letter=p.lang==="en"?r.letterEn:r.letter;
      const fl=p.lang==="en"?(normalize(val).charAt(0)).toUpperCase():firstLetter(val);
      if(fl!==(p.lang==="en"?letter:normLetter(letter)))return false;
      return catValid(ci,letter,val,p.lang);}; // النبات والجماد: تحقق قاموسي صارم فوق الحرف
    const norm={};catsAr.forEach(c=>norm[c]={});
    players.forEach(p=>{const a=answers.get(p.id);catsAr.forEach((c,ci)=>{
      const key=p.lang==="en"?CATEGORIES_EN[ci]:c;const val=a&&a.payload?(a.payload[key]||a.payload[c]||""):"";
      if(catOk(p,ci,val)){const k=normalize(val);(norm[c][k]=norm[c][k]||[]).push(p.id);}
    });});
    players.forEach(p=>{const a=answers.get(p.id);let pts=0;const detail={};
      const getV=ci=>{const c=catsAr[ci];const key=p.lang==="en"?CATEGORIES_EN[ci]:c;return a&&a.payload?(a.payload[key]||a.payload[c]||""):"";};
      const mandatoryOk=!!(String(getV(2)).trim()&&String(getV(3)).trim()); // النبات والجماد إجباريان: بدونهما لا نقاط هذه الجولة
      catsAr.forEach((c,ci)=>{const key=p.lang==="en"?CATEGORIES_EN[ci]:c;const val=a&&a.payload?(a.payload[key]||a.payload[c]||""):"";
        let cp=0;if(mandatoryOk&&catOk(p,ci,val))cp=norm[c][normalize(val)].length===1?200:100;
        detail[key]={value:val,points:cp,valid:catOk(p,ci,val)};pts+=cp;});
      if(a&&pts>0){const el=Math.min(a.at-roundStartedAt,limitMs);pts+=Math.round(100*(1-el/limitMs));}
      p.score+=pts;perPlayer.push({name:p.name,points:pts,detail});});
    lastResults={round:roundIdx+1,type:r.type,letter:r.letter,letterEn:r.letterEn,perPlayer};
  }
  { let topP=null,topG=0;
    players.forEach(p=>{let gain=p.score-(scoreBefore.get(p.id)||0);
      if(gain>0&&doubleRound){p.score+=gain;gain*=2;}
      if(gain>0&&p.doubleNext){p.score+=gain;p.doubleNext=false;gain*=2;}
      if(gain>topG){topG=gain;topP=p;}});
    if(topP&&topP.powers&&topP.powers.length<3){topP.powers.push(Math.random()<0.5?"x2":"steal");topP.cardsEarned=(topP.cardsEarned||0)+1;}
  }
  if(lastResults)lastResults.double=doubleRound;
  { let fastest=null,fastestAt=Infinity;
    players.forEach(p=>{const pp=perPlayer.find(x=>x.name===p.name);const a=answers.get(p.id);
      if(pp&&pp.given!==null&&pp.given!==undefined&&pp.given!=="")p.stAns=(p.stAns||0)+1;
      if(pp&&pp.correct){p.streak=(p.streak||0)+1;p.stCor=(p.stCor||0)+1;if(p.streak>=3)awardBadge(p,"fire");
        if(a){const dt=a.at-roundStartedAt;if(p.stBest===null||dt<p.stBest)p.stBest=dt;}
        if(a&&a.at<fastestAt){fastestAt=a.at;fastest=p;}}
      else if(pp&&pp.given!==null&&pp.given!==undefined&&pp.given!==""){p.streak=0;p.wrong=(p.wrong||0)+1;
        if(p.wrong===2)p.mocked=(p.mocked||0)+1;}
      else if(pp){p.streak=0;}});
    if(fastest)awardBadge(fastest,"bolt");
  }
  if(roundIdx+1>=rounds.length){phase="finished";onGameFinished();}
  else{phase="results";later(()=>startRound(roundIdx+1),RESULTS_MS);}
}

// ---------- ألعاب حركية: متاهة / ثعبان / عدّاء ----------
function genMaze(w,h){const cells=new Array(w*h).fill(15);const seen=new Array(w*h).fill(false);const stack=[[0,0]];seen[0]=true;
  const dirs=[[0,-1,1,4],[1,0,2,8],[0,1,4,1],[-1,0,8,2]];
  while(stack.length){const cur=stack[stack.length-1];const x=cur[0],y=cur[1],i=y*w+x;
    const opts=dirs.filter(d=>{const nx=x+d[0],ny=y+d[1];return nx>=0&&ny>=0&&nx<w&&ny<h&&!seen[ny*w+nx];});
    if(!opts.length){stack.pop();continue;}
    const d=opts[Math.floor(Math.random()*opts.length)];const nx=x+d[0],ny=y+d[1],ni=ny*w+nx;
    cells[i]&=~d[2];cells[ni]&=~d[3];seen[ni]=true;stack.push([nx,ny]);}
  return {cells,w,h};}
function startArcade(kind){game=kind;lastResults=null;phase="board";
  arcade={kind,dice:new Map(),endsAt:Date.now()+(kind==="maze"?90000:kind==="snake"?75000:kind==="dice"?15000:60000),scores:new Map(),finishOrder:[],positions:new Map(),maze:null,taps:new Map(),goAt:0};
  if(kind==="maze"){arcade.maze=genMaze(13,13);players.forEach(p=>arcade.positions.set(p.id,{x:0,y:0}));}
  if(kind==="reaction"){arcade.goAt=Date.now()+2500+Math.floor(Math.random()*3500);arcade.endsAt=arcade.goAt+8000;}
  if(kind==="taprace"){arcade.endsAt=Date.now()+45000;}
  later(finishArcade,arcade.endsAt-Date.now());}
function finishArcade(){if(!arcade||phase!=="board")return;const k=arcade.kind;
  if(k==="snake")players.forEach(p=>{p.score+=(arcade.scores.get(p.id)||0)*50;});
  else if(k==="runner")players.forEach(p=>{p.score+=Math.floor(arcade.scores.get(p.id)||0);});
  else if(k==="maze"){const pts=[1000,800,600,400,200,100,100,100];arcade.finishOrder.forEach((pid,i)=>{const p=players.find(x=>x.id===pid);if(p)p.score+=pts[Math.min(i,pts.length-1)];});}
  else if(k==="reaction"){const pts=[1000,800,600,400,200,100,100,100];
    const ranked=players.filter(p=>(arcade.taps.get(p.id)||-1)>=0).sort((a,b)=>arcade.taps.get(a.id)-arcade.taps.get(b.id));
    ranked.forEach((p,i)=>{p.score+=pts[Math.min(i,pts.length-1)];});}
  else if(k==="taprace"){const pts=[1000,800,600,400,200,100,100,100];
    const ranked=[...players].sort((a,b)=>(arcade.scores.get(b.id)||0)-(arcade.scores.get(a.id)||0));
    ranked.forEach((p,i)=>{if((arcade.scores.get(p.id)||0)>0)p.score+=pts[Math.min(i,pts.length-1)];});}
  else if(k==="dice"){const pts=[1000,800,600,400,200,100,100,100];
    const ranked=[...players].sort((a,b)=>{const da=arcade.dice.get(a.id)||{best:0,bestAt:0,rolls:0},db=arcade.dice.get(b.id)||{best:0,bestAt:0,rolls:0};
      return db.best-da.best||da.bestAt-db.bestAt||db.rolls-da.rolls;});
    ranked.forEach((p,i)=>{const d=arcade.dice.get(p.id);if(d&&d.best>0)p.score+=pts[Math.min(i,pts.length-1)];});}
  phase="finished";onGameFinished();}

// ---------- إكس أو ----------
function tttWinner(b){const L=[[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]];
  for(const l of L)if(b[l[0]]&&b[l[0]]===b[l[1]]&&b[l[1]]===b[l[2]])return{mark:b[l[0]],line:l};return null;}
function startTTT(){
  ttt={board:Array(9).fill(null),xId:players[0].id,oId:players[1].id,turnId:players[0].id,over:false,winnerId:null,draw:false,line:null};
  game="ttt";phase="board";
}

// ---------- شطرنج ----------
const CH={ // محرك شطرنج مبسط بقوانين كاملة: أسر، تبييت، أخذ بالمرور، ترقية لوزير
  start(){const back=["R","N","B","Q","K","B","N","R"];const b=Array(64).fill(null);
    for(let c=0;c<8;c++){b[c]="b"+back[c];b[8+c]="bP";b[48+c]="wP";b[56+c]="w"+back[c];}
    return {board:b,turn:"w",castling:{wK:true,wQ:true,bK:true,bQ:true},ep:-1,over:false,winner:null,draw:false,lastMove:null,inCheck:false};},
  rc(i){return [Math.floor(i/8),i%8];}, idx(r,c){return r*8+c;}, inside(r,c){return r>=0&&r<8&&c>=0&&c<8;},
  attacked(b,sq,by){const [r,c]=CH.rc(sq);
    // بيادق
    const pr=by==="w"?r+1:r-1;
    for(const dc of[-1,1]){if(CH.inside(pr,c+dc)){const p=b[CH.idx(pr,c+dc)];if(p===by+"P")return true;}}
    for(const[dr,dc]of[[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]){const rr=r+dr,cc=c+dc;if(CH.inside(rr,cc)&&b[CH.idx(rr,cc)]===by+"N")return true;}
    for(let dr=-1;dr<=1;dr++)for(let dc=-1;dc<=1;dc++){if(!dr&&!dc)continue;const rr=r+dr,cc=c+dc;if(CH.inside(rr,cc)&&b[CH.idx(rr,cc)]===by+"K")return true;}
    for(const[dirs,types]of[[[[-1,0],[1,0],[0,-1],[0,1]],"RQ"],[[[-1,-1],[-1,1],[1,-1],[1,1]],"BQ"]]){
      for(const[dr,dc]of dirs){let rr=r+dr,cc=c+dc;while(CH.inside(rr,cc)){const p=b[CH.idx(rr,cc)];if(p){if(p[0]===by&&types.includes(p[1]))return true;break;}rr+=dr;cc+=dc;}}}
    return false;},
  pseudo(st,color){const b=st.board,moves=[];
    const push=(from,to,extra)=>moves.push(Object.assign({from,to},extra||{}));
    for(let i=0;i<64;i++){const p=b[i];if(!p||p[0]!==color)continue;const[r,c]=CH.rc(i),t=p[1];
      if(t==="P"){const dir=color==="w"?-1:1,startRow=color==="w"?6:1,lastRow=color==="w"?0:7;
        const one=CH.idx(r+dir,c);if(CH.inside(r+dir,c)&&!b[one]){push(i,one,{promo:r+dir===lastRow});const two=CH.idx(r+2*dir,c);if(r===startRow&&!b[two])push(i,two,{dbl:true});}
        for(const dc of[-1,1]){const rr=r+dir,cc=c+dc;if(!CH.inside(rr,cc))continue;const j=CH.idx(rr,cc);
          if(b[j]&&b[j][0]!==color)push(i,j,{promo:rr===lastRow});else if(j===st.ep)push(i,j,{ep:true});}}
      else if(t==="N"||t==="K"){const ds=t==="N"?[[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]:[[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]];
        for(const[dr,dc]of ds){const rr=r+dr,cc=c+dc;if(!CH.inside(rr,cc))continue;const j=CH.idx(rr,cc);if(!b[j]||b[j][0]!==color)push(i,j);}}
      else{const dirs=t==="B"?[[-1,-1],[-1,1],[1,-1],[1,1]]:t==="R"?[[-1,0],[1,0],[0,-1],[0,1]]:[[-1,-1],[-1,0],[-1,1],[0,-1],[0,1],[1,-1],[1,0],[1,1]];
        for(const[dr,dc]of dirs){let rr=r+dr,cc=c+dc;while(CH.inside(rr,cc)){const j=CH.idx(rr,cc);if(!b[j])push(i,j);else{if(b[j][0]!==color)push(i,j);break;}rr+=dr;cc+=dc;}}}
    }
    // تبييت
    const home=color==="w"?60:4,enemy=color==="w"?"b":"w";
    const rights=color==="w"?[st.castling.wK,st.castling.wQ]:[st.castling.bK,st.castling.bQ];
    if(b[home]===color+"K"&&!CH.attacked(b,home,enemy)){
      if(rights[0]&&!b[home+1]&&!b[home+2]&&b[home+3]===color+"R"&&!CH.attacked(b,home+1,enemy)&&!CH.attacked(b,home+2,enemy))push(home,home+2,{castle:"K"});
      if(rights[1]&&!b[home-1]&&!b[home-2]&&!b[home-3]&&b[home-4]===color+"R"&&!CH.attacked(b,home-1,enemy)&&!CH.attacked(b,home-2,enemy))push(home,home-2,{castle:"Q"});}
    return moves;},
  legal(st,color){return CH.pseudo(st,color).filter(m=>{const b=st.board.slice();CH.applyOn(b,st,m);const k=b.indexOf(color+"K");return !CH.attacked(b,k,color==="w"?"b":"w");});},
  applyOn(b,st,m){const p=b[m.from];b[m.from]=null;
    if(m.ep)b[st.ep+(p[0]==="w"?8:-8)]=null;
    b[m.to]=m.promo?p[0]+"Q":p;
    if(m.castle==="K"){b[m.to-1]=b[m.to+1];b[m.to+1]=null;}
    if(m.castle==="Q"){b[m.to+1]=b[m.to-2];b[m.to-2]=null;}},
  move(st,m){CH.applyOn(st.board,st,m);
    if(st.board[60]!=="wK"){st.castling.wK=st.castling.wQ=false;}
    if(st.board[4]!=="bK"){st.castling.bK=st.castling.bQ=false;}
    if(m.from===63||m.to===63)st.castling.wK=false; if(m.from===56||m.to===56)st.castling.wQ=false;
    if(m.from===7||m.to===7)st.castling.bK=false; if(m.from===0||m.to===0)st.castling.bQ=false;
    st.ep=m.dbl?(m.from+m.to)/2:-1; st.lastMove={from:m.from,to:m.to};
    st.turn=st.turn==="w"?"b":"w";
    const legal=CH.legal(st,st.turn),king=st.board.indexOf(st.turn+"K");
    st.inCheck=CH.attacked(st.board,king,st.turn==="w"?"b":"w");
    if(legal.length===0){st.over=true;if(st.inCheck){st.winner=st.turn==="w"?"b":"w";}else st.draw=true;}}
};
function startChess(){chess=CH.start();chess.whiteId=players[0].id;chess.blackId=players[1].id;game="chess";phase="board";}

// ---------- تصويت المضيف واللعبة ----------
function hvCount(id){let n=0;hostVotes.forEach((c,v)=>{if(c===id&&players.some(x=>x.id===v))n++;});return n;}
function tallyHost(){ // أعلى الأصوات يفوز، وعند التعادل الأسبق انضماماً (players مرتبة زمنياً)
  let best=null,bestN=0;
  players.forEach(p=>{const n=hvCount(p.id);if(n>bestN){best=p.id;bestN=n;}});
  hostId=bestN>0?best:null;
}
function topGame(){ // اللعبة الأعلى أصواتاً؛ التعادل يُحسم بترتيب GAMES الثابت
  const counts={};gameVotes.forEach((g,pid)=>{if(players.some(x=>x.id===pid))counts[g]=(counts[g]||0)+1;});
  let best=null,bestN=0;
  for(const g of GAMES){const n=counts[g]||0;if(n>bestN){best=g;bestN=n;}}
  return {game:best,count:bestN,counts};
}

// ---------- الحالة للعميل ----------
function stateFor(p){
  const en=p&&p.lang==="en";
  const tg=topGame();
  const s={phase,game,you:p?{id:p.id,name:p.name,lang:p.lang,isHost:hostId===p.id}:null,
    hostId,hostName:hostId?(players.find(x=>x.id===hostId)||{}).name||null:null,
    yourHostVote:p?hostVotes.get(p.id)||null:null,
    yourGameVote:p?gameVotes.get(p.id)||null:null,
    gameVoteCounts:tg.counts,topGame:tg.game,topGameVotes:tg.count,
    players:players.map(x=>({id:x.id,name:x.name,score:x.score,lang:x.lang,isHost:hostId===x.id,hostVotes:hvCount(x.id),answered:answers.has(x.id),avatar:x.avatar||"",color:x.color||"",team:x.team||null,badges:x.badges||[]})),
    maxPlayers:MAX_PLAYERS,
    round:phase==="round"?publicRound(p?p.lang:"ar",p?p.id:null):null,
    results:(phase==="results"||phase==="finished")&&lastResults?{...lastResults,correctText:en?lastResults.correctEn:lastResults.correctAr}:null,
    standings:phase==="finished"?players.map(x=>({name:x.name,score:x.score,avatar:x.avatar||"",team:x.team||null,badges:x.badges||[]})).sort((a,b)=>b.score-a.score):null,
    yourMocked:p?(p.mocked||0):0, yourBadges:p?(p.badges||[]):[],
    settings,lastGame,champs:champs.slice(-8),teamsOn,
    teamTotals:teamsOn?Object.fromEntries(TEAM_IDS.slice(0,teamCount).map(tc=>[tc,players.filter(x=>x.team===tc).reduce((a,x)=>a+x.score,0)])):null, teamCount,
    tour:tour?{active:tour.active,done:!!tour.done,idx:tour.idx,total:tour.queue.length,next:(tour.active&&tour.queue[tour.idx])||null}:null,
    reactions:reactions.filter(r=>Date.now()-r.at<6000),
    powers:p?(p.powers||[]):[],doubleNext:p?!!p.doubleNext:false};
  { let bg=null,bgp=0; if(p&&p.gameStats)for(const k in p.gameStats)if(p.gameStats[k]>bgp){bgp=p.gameStats[k];bg=k;} s.yourStats=(p&&phase==="finished")?{ans:p.stAns||0,cor:p.stCor||0,acc:(p.stAns?Math.round(100*(p.stCor||0)/p.stAns):0),bestMs:p.stBest,bestGame:bg,bestGamePts:bgp}:null;
  s.intro=phase==="intro"?{game:introGame,endsAt:introEndsAt}:null; }
  if(game==="ttt"&&ttt)s.ttt={board:ttt.board,xName:(players.find(x=>x.id===ttt.xId)||{}).name,oName:(players.find(x=>x.id===ttt.oId)||{}).name,
    yourMark:p?(p.id===ttt.xId?"X":p.id===ttt.oId?"O":null):null,turnName:(players.find(x=>x.id===ttt.turnId)||{}).name,
    over:ttt.over,draw:ttt.draw,winnerName:ttt.winnerId?(players.find(x=>x.id===ttt.winnerId)||{}).name:null,line:ttt.line};
  if(game==="chess"&&chess)s.chess={board:chess.board,turn:chess.turn,whiteName:(players.find(x=>x.id===chess.whiteId)||{}).name,
    blackName:(players.find(x=>x.id===chess.blackId)||{}).name,yourColor:p?(p.id===chess.whiteId?"w":p.id===chess.blackId?"b":null):null,
    over:chess.over,draw:chess.draw,inCheck:chess.inCheck,lastMove:chess.lastMove,
    winnerName:chess.winner?(players.find(x=>x.id===(chess.winner==="w"?chess.whiteId:chess.blackId))||{}).name:null};
  if(arcade&&(game==="maze"||game==="snake"||game==="runner"||game==="reaction"||game==="taprace"||game==="dice")){
    s.arcade={kind:arcade.kind,endsAt:arcade.endsAt,
      leaderboard:players.map(x=>({name:x.name,score:arcade.scores.get(x.id)||0})).sort((a,b)=>b.score-a.score),
      finishOrder:arcade.finishOrder.map(id=>(players.find(x=>x.id===id)||{}).name||""),
      yourScore:p?(arcade.scores.get(p.id)||0):0,
      yourFinished:p?arcade.finishOrder.includes(p.id):false};
    if(arcade.maze&&p)s.arcade.maze={cells:arcade.maze.cells,w:arcade.maze.w,h:arcade.maze.h,you:arcade.positions.get(p.id)||{x:0,y:0},
      others:players.filter(x=>x.id!==p.id).map(x=>({name:x.name,pos:arcade.positions.get(x.id),done:arcade.finishOrder.includes(x.id)}))};
    if(arcade.kind==="reaction")s.arcade.reaction={goAt:arcade.goAt,go:Date.now()>=arcade.goAt,yourMs:p?(arcade.taps.has(p.id)?arcade.taps.get(p.id):null):null,
      board:players.map(x=>({name:x.name,ms:arcade.taps.has(x.id)?arcade.taps.get(x.id):null})).sort((a,b)=>(a.ms==null?1e9:a.ms<0?1e8:a.ms)-(b.ms==null?1e9:b.ms<0?1e8:b.ms))};
    if(arcade.kind==="taprace")s.arcade.target=100;
    if(arcade.kind==="dice"){const md=p?arcade.dice.get(p.id):null;
      s.arcade.dice={yourLast:md?md.last:0,yourBest:md?md.best:0,yourRolls:md?md.rolls:0,
        board:players.map(x=>{const d=arcade.dice.get(x.id)||{best:0,rolls:0,bestAt:0};return{name:x.name,best:d.best,rolls:d.rolls,bestAt:d.bestAt};}).sort((a,b)=>b.best-a.best||a.bestAt-b.bestAt)};}
  }
  if(game==="impostor"&&imp&&p){
    s.impostor={sub:imp.sub,endsAt:imp.endsAt,yourWord:p.id===imp.impId?(en?imp.pair.bEn:imp.pair.b):(en?imp.pair.aEn:imp.pair.a),
      youAreImpostor:imp.sub==="done"?p.id===imp.impId:undefined,
      yourVote:imp.votes.get(p.id)||null,votesIn:imp.votes.size,playersCount:players.length,
      result:imp.sub==="done"?{impName:(players.find(x=>x.id===imp.impId)||{}).name||"",accusedName:imp.accusedId?(players.find(x=>x.id===imp.accusedId)||{}).name||"":null,caught:imp.caught,word:en?imp.pair.aEn:imp.pair.a,impWord:en?imp.pair.bEn:imp.pair.b}:null};
  }
  if(game==="wordguess"&&wg&&p){
    s.wordguess={len:wg.word.length,endsAt:wg.endsAt,yourTries:wg.tries.get(p.id)||[],yourSolved:wg.solvedAt.has(p.id),
      others:players.filter(x=>x.id!==p.id).map(x=>({name:x.name,tries:(wg.tries.get(x.id)||[]).length,solved:wg.solvedAt.has(x.id)})),
      word:phase==="finished"?wg.wordRaw:null};
  }
  if(game==="hangman"&&hg&&p){
    const my=hg.tries.get(p.id)||{guessed:[],wrong:0};
    s.hangman={endsAt:hg.endsAt,len:hg.word.length,
      boxes:hg.word.split("").map(ch=>my.guessed.includes(ch)?ch:null),
      yourGuessed:my.guessed,yourWrong:my.wrong,yourSolved:hg.solvedAt.has(p.id),
      others:players.filter(x=>x.id!==p.id).map(x=>{const o=hg.tries.get(x.id)||{guessed:[],wrong:0};return{name:x.name,revealed:hg.word.split("").filter(c=>o.guessed.includes(c)).length,wrong:o.wrong,solved:hg.solvedAt.has(x.id)};}),
      word:phase==="finished"?hg.wordRaw:null};
  }
  if(game==="typerace"&&tr&&p){
    s.typerace={endsAt:tr.endsAt,sentence:tr.sentence,yourMs:tr.doneAt.get(p.id)||null,
      board:players.map(x=>({name:x.name,ms:tr.doneAt.get(x.id)||null})).sort((a,b)=>(a.ms||1e18)-(b.ms||1e18))};
  }
  if(game==="memory"&&mem&&p){
    const mb=mem.boards.get(p.id);
    s.memory={endsAt:mem.endsAt,yourPairs:mb?mb.pairs:0,
      cards:mb?mb.deck.map((e,i)=>({e:(mb.matched[i]||mb.open.includes(i))?e:-1,by:null})):[],
      board:players.map(x=>{const b=mem.boards.get(x.id);return{name:x.name,pairs:b?b.pairs:0};}).sort((a,b)=>b.pairs-a.pairs)};
  }
  if(game==="uno"&&uno&&p){
    s.uno={round:uno.round,sub:uno.sub,top:uno.discard[uno.discard.length-1],currentColor:uno.currentColor,dir:uno.dir,
      turnName:(players[uno.turnIdx]||{}).name||"",yourTurn:players[uno.turnIdx]&&players[uno.turnIdx].id===p.id,
      yourHand:uno.hands.get(p.id)||[],drewIdx:uno.drewIdx,deckCount:uno.deck.length,
      counts:players.map(x=>({name:x.name,count:(uno.hands.get(x.id)||[]).length,turn:players[uno.turnIdx]&&players[uno.turnIdx].id===x.id})),
      lastRound:uno.lastRound};
  }
  return s;
}

// ---------- المحتال ----------
function startImpostor(){const pair=IMPOSTOR[Math.floor(Math.random()*IMPOSTOR.length)];
  imp={pair,impId:players[Math.floor(Math.random()*players.length)].id,sub:"discuss",endsAt:Date.now()+75000,votes:new Map(),accusedId:null,caught:false};
  game="impostor";phase="board";lastResults=null;
  later(()=>{if(imp&&imp.sub==="discuss"){imp.sub="vote";imp.endsAt=Date.now()+45000;later(()=>resolveImpostor(),45000);}},75000);}
function resolveImpostor(){if(!imp||imp.sub==="done")return;imp.sub="done";
  const cnt=new Map();imp.votes.forEach(t=>cnt.set(t,(cnt.get(t)||0)+1));
  let best=null,bn=0;cnt.forEach((n,t)=>{if(n>bn){bn=n;best=t;}});
  imp.accusedId=best;imp.caught=best===imp.impId;
  if(imp.caught)players.forEach(p=>{if(p.id!==imp.impId)p.score+=300;});
  else{const ip=players.find(p=>p.id===imp.impId);if(ip)ip.score+=700;}
  phase="finished";}
// ---------- خمّن الكلمة ----------
const VM_THEMES=[["🍎","🍌","🍇","🍓","🍉","🍊","🍋","🍒","🍑","🥝"],["🐶","🐱","🐭","🐰","🦊","🐻","🐼","🐸","🐵","🐷"],["🚗","🚕","🚌","🚲","🏍️","🚂","✈️","🚢","🚁","🚜"],["🍔","🍕","🍟","🌮","🍩","🍦","🍿","🍫","🍪","🍰"],["⚽","🏀","🎾","🏐","🎱","🏓","🏸","🥊","🎯","🎮"]];
function buildVisualRounds(){const out=[];
  for(let i=0;i<RC;i++){const pool=VM_THEMES[Math.floor(Math.random()*VM_THEMES.length)];
    const grid=[];for(let k=0;k<9;k++)grid.push(pool[Math.floor(Math.random()*pool.length)]);
    const uniq=[...new Set(grid)];const notIn=pool.filter(e=>!uniq.includes(e));
    const kind=["present","absent","count"][Math.floor(Math.random()*3)];
    let q,qEn,opts,correct;
    if(kind==="absent"&&notIn.length){const c=notIn[Math.floor(Math.random()*notIn.length)];const dec=shuffle(uniq).slice(0,3);opts=shuffle([c,...dec]);correct=opts.indexOf(c);q="أي واحد ما كان موجوداً بالشبكة؟";qEn="Which one was NOT in the grid?";}
    else if(kind==="count"){const t2=uniq[Math.floor(Math.random()*uniq.length)];const cnt=grid.filter(e=>e===t2).length;const nums=[...new Set([cnt,cnt+1,Math.max(0,cnt-1),cnt+2])].slice(0,4);opts=shuffle(nums.map(String));correct=opts.indexOf(String(cnt));q="كم مرة ظهر "+t2+" بالشبكة؟";qEn="How many times did "+t2+" appear in the grid?";}
    else{const c=uniq[Math.floor(Math.random()*uniq.length)];const dec=shuffle(notIn).slice(0,3);opts=shuffle([c,...dec]);correct=opts.indexOf(c);q="أي واحد كان موجوداً بالشبكة؟";qEn="Which one was IN the grid?";}
    out.push({type:"mcq",q,qEn,options:opts,optionsEn:opts,correct,grid});}
  return out;}
function buildTrueFalseRounds(){return shuffle([...TRUEFALSE]).slice(0,RC).map(x=>({type:"mcq",q:x.t,qEn:x.tEn,options:["✅ صح","❌ خطأ"],optionsEn:["✅ True","❌ False"],correct:x.a?0:1}));}
function startHangman(){const raw=HANG_WORDS[Math.floor(Math.random()*HANG_WORDS.length)];
  hg={word:normalize(raw),wordRaw:raw,tries:new Map(),solvedAt:new Map(),endsAt:Date.now()+120000};
  game="hangman";phase="board";lastResults=null;later(()=>finishHangman(),120000);}
function hangRevealed(p){const my=hg.tries.get(p.id)||{guessed:[],wrong:0};return hg.word.split("").filter(c=>my.guessed.includes(c)).length;}
function finishHangman(){if(!hg||phase!=="board")return;
  const pts=[1000,800,600,400,200,100,100,100];
  const solved=players.filter(p=>hg.solvedAt.has(p.id)).sort((a,b)=>(((hg.tries.get(a.id)||{}).wrong||0)-((hg.tries.get(b.id)||{}).wrong||0))||(hg.solvedAt.get(a.id)-hg.solvedAt.get(b.id)));
  solved.forEach((p,i)=>{p.score+=pts[Math.min(i,pts.length-1)];});
  players.filter(p=>!hg.solvedAt.has(p.id)&&hangRevealed(p)>=Math.ceil(hg.word.length/2)).forEach(p=>p.score+=150);
  phase="finished";onGameFinished();}
function startTyperace(){const host=players.find(p=>p.id===hostId)||players[0];const en=host&&host.lang==="en";const bank=en?TYPE_EN:TYPE_AR;
  tr={sentence:bank[Math.floor(Math.random()*bank.length)],doneAt:new Map(),startAt:Date.now(),endsAt:Date.now()+90000};
  game="typerace";phase="board";lastResults=null;later(()=>finishTyperace(),90000);}
function finishTyperace(){if(!tr||phase!=="board")return;
  const pts=[1000,800,600,400,200,100,100,100];
  const ranked=players.filter(p=>tr.doneAt.has(p.id)).sort((a,b)=>tr.doneAt.get(a.id)-tr.doneAt.get(b.id));
  ranked.forEach((p,i)=>{p.score+=pts[Math.min(i,pts.length-1)];});
  phase="finished";onGameFinished();}
function startWordGuess(){const host=players.find(p=>p.id===hostId)||players[0];
  const en=host&&host.lang==="en";const bank=en?WORDS_EN:WORDS_AR;
  const raw=bank[Math.floor(Math.random()*bank.length)];
  wg={word:en?raw:normalize(raw),wordRaw:raw,tries:new Map(),solvedAt:new Map(),endsAt:Date.now()+150000};
  game="wordguess";phase="board";lastResults=null;
  later(()=>finishWordGuess(),150000);}
function finishWordGuess(){if(!wg||phase!=="board")return;
  const pts=[1000,800,600,400,200,100,100,100];
  const ranked=players.filter(p=>wg.solvedAt.has(p.id)).sort((a,b)=>((wg.tries.get(a.id)||[]).length-(wg.tries.get(b.id)||[]).length)||(wg.solvedAt.get(a.id)-wg.solvedAt.get(b.id)));
  ranked.forEach((p,i)=>{p.score+=pts[Math.min(i,pts.length-1)];});
  phase="finished";onGameFinished();}
function guessFeedback(word,g){const fb=new Array(word.length).fill(0);const rest={};
  for(let i=0;i<word.length;i++){if(g[i]===word[i])fb[i]=2;else rest[word[i]]=(rest[word[i]]||0)+1;}
  for(let i=0;i<word.length;i++){if(fb[i]!==2&&rest[g[i]]>0){fb[i]=1;rest[g[i]]--;}}
  return fb;}
// ---------- مطابقة الذاكرة ----------
const MEM_EMOJIS=["🍎","🍕","🚗","🐶","⚽","🎸","🚀","🌙","⭐","🍇","🦁","🎧"];
function startMemory(){const boards=new Map();
  players.forEach(p=>boards.set(p.id,{deck:shuffle([...MEM_EMOJIS,...MEM_EMOJIS]),matched:new Array(24).fill(false),open:[],closeAt:0,pairs:0,lastAt:0}));
  mem={boards,endsAt:Date.now()+60000};
  game="memory";phase="board";lastResults=null;
  later(()=>finishMemory(),60000);}
function finishMemory(){if(!mem||phase!=="board")return;
  const pts=[1000,800,600,400,200,100,100,100];
  const gp=p=>{const b=mem.boards.get(p.id);return b?b.pairs:0;};
  const gl=p=>{const b=mem.boards.get(p.id);return b?b.lastAt:Infinity;};
  const ranked=[...players].sort((a,b)=>gp(b)-gp(a)||gl(a)-gl(b));
  ranked.forEach((p,i)=>{if(gp(p)>0)p.score+=pts[Math.min(i,pts.length-1)];});
  phase="finished";onGameFinished();}
// ---------- أونو ----------
function unoDeck(){const cols=["r","y","g","b"];const d=[];
  for(const c of cols){d.push({c,v:"0"});
    for(let n=1;n<=9;n++){d.push({c,v:String(n)});d.push({c,v:String(n)});}
    for(const a of ["skip","rev","draw2"]){d.push({c,v:a});d.push({c,v:a});}}
  for(let i=0;i<4;i++){d.push({c:"w",v:"wild"});d.push({c:"w",v:"wild4"});}
  return shuffle(d);}
function unoValue(card){if(card.v==="wild"||card.v==="wild4")return 50;
  if(card.v==="skip"||card.v==="rev"||card.v==="draw2")return 20;
  return parseInt(card.v)||0;}
function unoDrawCards(n){const out=[];for(let i=0;i<n;i++){if(!uno.deck.length){const top=uno.discard.pop();uno.deck=shuffle(uno.discard);uno.discard=[top];}
    if(uno.deck.length)out.push(uno.deck.pop());}return out;}
function unoAdvance(steps){const n=players.length;uno.turnIdx=((uno.turnIdx+uno.dir*steps)%n+n)%n;uno.drewIdx=null;}
function startUno(){uno={round:1,sub:"play",lastRound:null};game="uno";phase="board";lastResults=null;unoDeal();}
function unoDeal(){uno.deck=unoDeck();uno.discard=[];uno.hands=new Map();
  players.forEach(p=>uno.hands.set(p.id,uno.deck.splice(0,7)));
  let top=uno.deck.pop();
  while(top.v==="wild4"){uno.deck.unshift(top);uno.deck=shuffle(uno.deck);top=uno.deck.pop();}
  uno.discard.push(top);
  uno.currentColor=top.c==="w"?["r","y","g","b"][Math.floor(Math.random()*4)]:top.c;
  uno.dir=1;uno.turnIdx=0;uno.drewIdx=null;uno.sub="play";}
function unoPlayable(card){const top=uno.discard[uno.discard.length-1];
  return card.c==="w"||card.c===uno.currentColor||card.v===top.v;}
function unoEndRound(winner){let pts=0;
  players.forEach(p=>{if(p.id!==winner.id)(uno.hands.get(p.id)||[]).forEach(c=>pts+=unoValue(c));});
  winner.score+=pts;uno.lastRound={winnerName:winner.name,points:pts,round:uno.round};uno.sub="roundEnd";
  if(uno.round>=RC){phase="finished";onGameFinished();}
  else later(()=>{if(uno&&uno.sub==="roundEnd"){uno.round++;unoDeal();}},8000);}
// ---------- HTTP ----------
function auth(body){return players.find(p=>p.id===body.playerId&&p.token===body.token)||null;}
function backToLobby(){clearTimers();game=null;rounds=[];roundIdx=-1;answers=new Map();lastResults=null;ttt=null;chess=null;arcade=null;uno=null;imp=null;wg=null;mem=null;hg=null;tr=null;phase="lobby";gameVotes.clear();}
async function handleApi(pathname,method,body,query,res){
  if(pathname==="/api/join"&&method==="POST"){
    const name=String(body.name||"").trim().slice(0,20);
    const lang=body.lang==="en"?"en":"ar";
    if(!name)return send(res,400,{error:lang==="en"?"Enter your name":"اكتب اسمك"});
    if(players.length>=MAX_PLAYERS)return send(res,400,{error:lang==="en"?"Room is full (12 players)":"الغرفة ممتلئة (12 لاعباً)"});
    const COLORS=["#e74c3c","#3498db","#2ecc71","#f39c12","#9b59b6","#e67e22","#1abc9c","#fd79a8","#00cec9","#6c5ce7","#d63031","#0984e3"];
    const mySeq=joinSeq++;
    const avRaw=String(body.avatar||"");
    const avatar=/^\/img\/av-[a-z0-9]+\.jpg$/.test(avRaw)?avRaw:[...avRaw].slice(0,2).join("");
    const p={id:crypto.randomUUID(),token:crypto.randomBytes(12).toString("hex"),name,lang,score:0,seq:mySeq,avatar,color:COLORS[mySeq%COLORS.length],powers:[],doubleNext:false,team:null,badges:Array.isArray(body.badges)?body.badges.filter(b=>BADGE_IDS.includes(b)).slice(0,5):[],streak:0,wrong:0,mocked:0,cardsEarned:0,hostGames:0,stAns:0,stCor:0,stBest:null,gameStats:{}};
    if(body.restoreScore){const rs=Number(body.restoreScore);if(rs>0)p.score=Math.min(999999,Math.floor(rs));}
    players.push(p);
    return send(res,200,{playerId:p.id,token:p.token,isHost:hostId===p.id});
  }
  if(pathname==="/api/settings"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(hostId!==p.id)return send(res,403,{error:"host only"});
    if([5,10,15].includes(body.rounds))settings.rounds=body.rounds;
    if([10,15,20].includes(body.time))settings.time=body.time;
    return send(res,200,{ok:true,settings});}
  if(pathname==="/api/rematch"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(hostId!==p.id)return send(res,403,{error:"host only"});
    if(phase!=="finished"||!lastGame)return send(res,400,{error:"no finished game"});
    const err=startGame(lastGame);
    if(err)return send(res,400,{error:err});
    return send(res,200,{ok:true});}
  if(pathname==="/api/introskip"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(p.id!==hostId)return send(res,403,{error:"host only"});
    if(phase!=="intro")return send(res,400,{error:"no intro"});
    const g=introGame;clearTimers();const e=beginGame(g);if(e)return send(res,400,{error:e});
    return send(res,200,{ok:true});
  }
  if(pathname==="/api/skipvote"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="round")return send(res,400,{error:"no round"});
    skipVotes.add(p.id);
    const need=Math.floor(players.length/2)+1;
    if(skipVotes.size>=need){answers.clear();closeRound();if(lastResults)lastResults.skipped=true;}
    return send(res,200,{ok:true,count:skipVotes.size,need});}
  if(pathname==="/api/react"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    const e=String(body.e||"");
    if(!["😂","🔥","👏","😮","❤️","😈"].includes(e))return send(res,400,{error:"bad emoji"});
    reactions.push({e,n:p.name,at:Date.now()});if(reactions.length>24)reactions=reactions.slice(-24);
    return send(res,200,{ok:true});}
  if(pathname==="/api/power"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(!p.powers)p.powers=[];
    const t=body.type;
    const ix=p.powers.indexOf(t);if(ix<0)return send(res,400,{error:"no card"});
    if(t==="x2"){if(p.doubleNext)return send(res,400,{error:"already active"});p.powers.splice(ix,1);p.doubleNext=true;return send(res,200,{ok:true});}
    if(t==="steal"){if(phase==="round"||phase==="board")return send(res,400,{error:"not now"});
      const leader=[...players].filter(x=>x.id!==p.id).sort((a,b)=>b.score-a.score)[0];
      if(!leader||leader.score<=0)return send(res,400,{error:"no target"});
      const amt=Math.min(100,leader.score);leader.score-=amt;p.score+=amt;p.powers.splice(ix,1);
      return send(res,200,{ok:true,stolen:amt,from:leader.name});}
    return send(res,400,{error:"bad card"});}
  if(pathname==="/api/teams"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(hostId!==p.id)return send(res,403,{error:"host only"});
    if(phase!=="lobby")return send(res,400,{error:"lobby only"});
    const act=body.action||"toggle";
    if(act==="on"){teamsOn=true;}
    else if(act==="off"){teamsOn=false;players.forEach(x=>x.team=null);}
    else if(act==="count"){teamCount=Math.max(2,Math.min(4,parseInt(body.count)||2));teamsOn=true;
      players.forEach(x=>{if(x.team&&!TEAM_IDS.slice(0,teamCount).includes(x.team))x.team=null;});}
    else if(act==="assign"){const tp=players.find(x=>x.id===body.targetId);
      if(!tp)return send(res,404,{error:"no player"});
      const tm=body.team||null;
      if(tm&&!TEAM_IDS.slice(0,teamCount).includes(tm))return send(res,400,{error:"bad team"});
      teamsOn=true;tp.team=tm;}
    else{teamsOn=!teamsOn;if(!teamsOn)players.forEach(x=>x.team=null);}
    return send(res,200,{ok:true,teamsOn,teamCount});}
  if(pathname==="/api/tourstart"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(hostId!==p.id)return send(res,403,{error:"host only"});
    if(phase!=="lobby")return send(res,400,{error:"game running"});
    const q=(Array.isArray(body.games)?body.games:[]).filter(g=>GAMES.includes(g)&&!(teamsOn&&NO_TEAM_GAMES.has(g))).slice(0,5);
    if(q.length<2)return send(res,400,{error:"pick 2-5 games"});
    players.forEach(x=>x.score=0);
    tour={queue:q,idx:0,active:true,done:false};
    const err=startGame(q[0]);
    if(err){tour=null;return send(res,400,{error:err});}
    return send(res,200,{ok:true});}
  if(pathname==="/api/vote-host"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="lobby")return send(res,400,{error:"lobby only"});
    if(!players.some(x=>x.id===body.candidateId))return send(res,400,{error:"bad candidate"});
    hostVotes.set(p.id,body.candidateId);
    tallyHost();
    return send(res,200,{ok:true,hostId});
  }
  if(pathname==="/api/vote-game"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="lobby")return send(res,400,{error:"lobby only"});
    if(!GAMES.includes(body.game))return send(res,400,{error:"bad game"});
    gameVotes.set(p.id,body.game);
    return send(res,200,{ok:true,topGame:topGame().game});
  }
  if(pathname==="/api/leave"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    players=players.filter(x=>x.id!==p.id);
    answers.delete(p.id);
    hostVotes.delete(p.id);gameVotes.delete(p.id);
    hostVotes.forEach((c,v)=>{if(c===p.id)hostVotes.delete(v);});
    if(arcade){arcade.positions.delete(p.id);arcade.scores.delete(p.id);
      arcade.finishOrder=arcade.finishOrder.filter(id=>id!==p.id);}
    if(players.length===0){backToLobby();hostId=null;}
    else if(phase==="board"&&(game==="ttt"||game==="chess")){backToLobby();}
    else if(phase==="board"&&game==="uno"&&uno){uno.hands.delete(p.id);
      if(players.length<2)backToLobby();
      else{if(uno.turnIdx>=players.length)uno.turnIdx=0;}}
    else if(phase==="board"&&game==="impostor"&&imp){if(p.id===imp.impId||players.length<3)backToLobby();}
    else if(phase==="board"&&game==="wordguess"&&wg){wg.tries.delete(p.id);wg.solvedAt.delete(p.id);}
    else if(phase==="board"&&game==="hangman"&&hg){hg.tries.delete(p.id);hg.solvedAt.delete(p.id);}
    else if(phase==="board"&&game==="typerace"&&tr){tr.doneAt.delete(p.id);}
    else if(phase==="board"&&game==="memory"&&mem){mem.boards.delete(p.id);}
    else if(phase==="round"&&players.every(x=>{const a=answers.get(x.id);return a&&!a.draft;})){closeRound();}
    tallyHost();
    return send(res,200,{ok:true,hostId});
  }
  if(pathname==="/api/state"&&method==="GET"){
    const p=players.find(x=>x.id===query.get("playerId"))||null;
    return send(res,200,stateFor(p));
  }
  if(pathname==="/api/select"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(!hostId||hostId!==p.id)return send(res,403,{error:"host only"});
    if(phase!=="lobby")return send(res,400,{error:"game running"});
    const tg=topGame();
    if(!tg.game)return send(res,400,{error:"no game votes"});
    if(body.game&&body.game!==tg.game)return send(res,400,{error:"not the top voted game",topGame:tg.game});
    const err=startGame(tg.game);
    if(err)return send(res,400,{error:err});
    return send(res,200,{ok:true});
  }
  if(pathname==="/api/draft"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="round")return send(res,400,{error:"no round"});
    const prev=answers.get(p.id);
    if(prev&&!prev.draft)return send(res,400,{error:"already answered"});
    answers.set(p.id,{payload:body.answer,at:prev?prev.at:Date.now(),draft:true});
    return send(res,200,{ok:true});
  }
  if(pathname==="/api/answer"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="round")return send(res,400,{error:"no round"});
    const prevA=answers.get(p.id);
    if(prevA&&!prevA.draft)return send(res,400,{error:"already answered"});
    answers.set(p.id,{payload:body.answer,at:prevA?prevA.at:Date.now()});
    // تغذية فورية: المجيب يرى صح/خطأ والإجابة الصحيحة مباشرة دون انتظار نهاية الجولة
    const r=rounds[roundIdx],en=p.lang==="en";let fb={type:r.type};
    if(r.odd){fb.odd=true;fb.given=en?r.optionsEn[body.answer]:r.options[body.answer];}
    else if(r.type==="mcq"){fb.correct=body.answer===r.correct;fb.correctText=en?r.optionsEn[r.correct]:r.options[r.correct];fb.given=en?r.optionsEn[body.answer]:r.options[body.answer];}
    else if(r.type==="written"||r.type==="picture"){fb.correct=matchAny(body.answer,en?r.acceptedEn:r.accepted)||matchAny(body.answer,r.accepted);
      fb.correctText=r.type==="picture"?(en?r.correctEn:r.correctAr):(en?r.acceptedEn[0]:r.accepted[0]);fb.given=body.answer;}
    else if(r.type==="categories"){fb.detail={};CATEGORIES_AR.forEach((c,ci)=>{const key=en?CATEGORIES_EN[ci]:c;
      const val=body.answer?(body.answer[key]||body.answer[c]||""):"";const letter=en?r.letterEn:r.letter;
      const fl=en?(normalize(val).charAt(0)).toUpperCase():firstLetter(val);
      const letterOk=!!val&&fl===(en?letter:normLetter(letter));
      fb.detail[key]={value:val,valid:letterOk&&catValid(ci,letter,val,p.lang)};});}
    if(answers.size>=players.length)closeRound();
    return send(res,200,{ok:true,feedback:fb});
  }
  if(pathname==="/api/score"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="board"||!arcade||(arcade.kind!=="snake"&&arcade.kind!=="runner"))return send(res,400,{error:"no arcade"});
    const v=Math.max(0,Math.floor(Number(body.score)||0));
    if(v>(arcade.scores.get(p.id)||0))arcade.scores.set(p.id,v);
    return send(res,200,{ok:true,score:arcade.scores.get(p.id)||0});
  }
  if(pathname==="/api/mazemove"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="board"||!arcade||arcade.kind!=="maze")return send(res,400,{error:"no maze"});
    if(arcade.finishOrder.includes(p.id))return send(res,200,{ok:true,finished:true});
    const pos=arcade.positions.get(p.id)||{x:0,y:0};const m=arcade.maze;const cell=m.cells[pos.y*m.w+pos.x];
    const d=body.dir;let nx=pos.x,ny=pos.y;
    if(d==="n"&&!(cell&1))ny--;else if(d==="e"&&!(cell&2))nx++;else if(d==="s"&&!(cell&4))ny++;else if(d==="w"&&!(cell&8))nx--;
    else return send(res,200,{ok:true,blocked:true,pos});
    arcade.positions.set(p.id,{x:nx,y:ny});
    let finished=false;
    if(nx===m.w-1&&ny===m.h-1){arcade.finishOrder.push(p.id);finished=true;
      if(arcade.finishOrder.length>=players.length){clearTimers();finishArcade();}}
    return send(res,200,{ok:true,pos:{x:nx,y:ny},finished});
  }
  if(pathname==="/api/move"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="board")return send(res,400,{error:"no board game"});
    if(game==="ttt"){
      if(!ttt||ttt.over)return send(res,400,{error:"over"});
      if(ttt.turnId!==p.id)return send(res,403,{error:"not your turn"});
      const cell=body.cell;
      if(!(cell>=0&&cell<9)||ttt.board[cell])return send(res,400,{error:"bad cell"});
      const mark=p.id===ttt.xId?"X":"O";
      ttt.board[cell]=mark;
      const w=tttWinner(ttt.board);
      if(w){ttt.over=true;ttt.line=w.line;ttt.winnerId=mark==="X"?ttt.xId:ttt.oId;
        const wp=players.find(x=>x.id===ttt.winnerId);if(wp)wp.score+=300;}
      else if(ttt.board.every(x=>x)){ttt.over=true;ttt.draw=true;players.forEach(x=>{if(x.id===ttt.xId||x.id===ttt.oId)x.score+=100;});}
      else ttt.turnId=ttt.turnId===ttt.xId?ttt.oId:ttt.xId;
      return send(res,200,{ok:true});
    }
    if(game==="chess"){
      if(!chess||chess.over)return send(res,400,{error:"over"});
      const myColor=p.id===chess.whiteId?"w":p.id===chess.blackId?"b":null;
      if(!myColor||chess.turn!==myColor)return send(res,403,{error:"not your turn"});
      const legal=CH.legal(chess,myColor);
      const m=legal.find(x=>x.from===body.from&&x.to===body.to);
      if(!m)return send(res,400,{error:"illegal move"});
      CH.move(chess,m);
      if(chess.over){if(chess.winner){const wp=players.find(x=>x.id===(chess.winner==="w"?chess.whiteId:chess.blackId));if(wp)wp.score+=500;}
        else if(chess.draw)players.forEach(x=>{if(x.id===chess.whiteId||x.id===chess.blackId)x.score+=150;});}
      return send(res,200,{ok:true});
    }
    return send(res,400,{error:"bad game"});
  }
  if(pathname==="/api/resign"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game==="chess"&&chess&&!chess.over&&(p.id===chess.whiteId||p.id===chess.blackId)){
      chess.over=true;chess.winner=p.id===chess.whiteId?"b":"w";
      const wp=players.find(x=>x.id===(chess.winner==="w"?chess.whiteId:chess.blackId));if(wp)wp.score+=500;
      return send(res,200,{ok:true});}
    return send(res,400,{error:"no chess"});
  }
  if(pathname==="/api/tap"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="board"||!arcade||arcade.kind!=="taprace")return send(res,400,{error:"no taprace"});
    const v=(arcade.scores.get(p.id)||0)+1;arcade.scores.set(p.id,v);
    if(v>=100){clearTimers();finishArcade();}
    return send(res,200,{ok:true,count:v});}
  if(pathname==="/api/diceroll"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="board"||!arcade||arcade.kind!=="dice")return send(res,400,{error:"no dice"});
    const roll=1+Math.floor(Math.random()*6);
    const d=arcade.dice.get(p.id)||{best:0,bestAt:0,rolls:0,last:0};
    if(d.rolls>=3)return send(res,400,{error:"٣ محاولات فقط"});
    d.rolls++;d.last=roll;if(roll>d.best){d.best=roll;d.bestAt=Date.now();}
    arcade.dice.set(p.id,d);arcade.scores.set(p.id,d.best);
    return send(res,200,{ok:true,roll,best:d.best,rolls:d.rolls});}
  if(pathname==="/api/reaction"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(phase!=="board"||!arcade||arcade.kind!=="reaction")return send(res,400,{error:"no reaction"});
    if(arcade.taps.has(p.id))return send(res,200,{ok:true,dup:true});
    const now=Date.now();
    if(now<arcade.goAt){arcade.taps.set(p.id,-1);return send(res,200,{ok:true,falseStart:true});}
    arcade.taps.set(p.id,now-arcade.goAt);
    if(players.every(x=>arcade.taps.has(x.id))){clearTimers();finishArcade();}
    return send(res,200,{ok:true,ms:now-arcade.goAt});}
  if(pathname==="/api/impvote"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="impostor"||!imp||imp.sub!=="vote")return send(res,400,{error:"no voting"});
    if(!players.some(x=>x.id===body.targetId))return send(res,400,{error:"bad target"});
    imp.votes.set(p.id,body.targetId);
    if(imp.votes.size>=players.length){clearTimers();resolveImpostor();}
    return send(res,200,{ok:true});}
  if(pathname==="/api/guess"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="wordguess"||!wg||phase!=="board")return send(res,400,{error:"no wordguess"});
    if(wg.solvedAt.has(p.id))return send(res,400,{error:"already solved"});
    const tries=wg.tries.get(p.id)||[];
    if(tries.length>=6)return send(res,400,{error:"no tries left"});
    const en=wg.wordRaw===wg.word;
    let g=en?String(body.word||"").toUpperCase().replace(/[^A-Z]/g,""):normalize(String(body.word||"")).replace(/\s/g,"");
    if(g.length!==wg.word.length)return send(res,400,{error:"bad length"});
    const fb=guessFeedback(wg.word,g);
    tries.push({guess:en?g:String(body.word||"").trim(),fb});wg.tries.set(p.id,tries);
    if(g===wg.word){wg.solvedAt.set(p.id,Date.now());
      if(players.every(x=>wg.solvedAt.has(x.id)||(wg.tries.get(x.id)||[]).length>=6)){clearTimers();finishWordGuess();}}
    else if(players.every(x=>wg.solvedAt.has(x.id)||(wg.tries.get(x.id)||[]).length>=6)){clearTimers();finishWordGuess();}
    return send(res,200,{ok:true,fb,solved:g===wg.word});}
  if(pathname==="/api/flip"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="memory"||!mem||phase!=="board")return send(res,400,{error:"no memory"});
    const bd=mem.boards.get(p.id);if(!bd)return send(res,400,{error:"no board"});
    const idx=Number(body.idx);
    if(!(idx>=0&&idx<24)||bd.matched[idx]||bd.open.includes(idx))return send(res,400,{error:"bad card"});
    if(Date.now()<bd.closeAt)return send(res,200,{ok:true,wait:true});
    bd.open.push(idx);
    if(bd.open.length===2){const [a,b]=bd.open;
      if(bd.deck[a]===bd.deck[b]){bd.matched[a]=true;bd.matched[b]=true;bd.pairs++;bd.lastAt=Date.now();bd.open=[];
        if(players.every(x=>{const bb=mem.boards.get(x.id);return !bb||bb.pairs>=12;})){clearTimers();finishMemory();}}
      else{bd.closeAt=Date.now()+900;later(()=>{if(mem&&mem.boards.get(p.id)===bd){bd.open=[];bd.closeAt=0;}},900);}}
    return send(res,200,{ok:true});}
  if(pathname==="/api/unoplay"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="uno"||!uno||uno.sub!=="play")return send(res,400,{error:"no uno"});
    if(!players[uno.turnIdx]||players[uno.turnIdx].id!==p.id)return send(res,403,{error:"not your turn"});
    const hand=uno.hands.get(p.id)||[];const idx=Number(body.handIdx);
    if(!(idx>=0&&idx<hand.length))return send(res,400,{error:"bad card"});
    if(uno.drewIdx!=null&&idx!==uno.drewIdx)return send(res,400,{error:"must play drawn card or pass"});
    const card=hand[idx];
    if(!unoPlayable(card))return send(res,400,{error:"card not playable"});
    if(card.c==="w"&&!["r","y","g","b"].includes(body.color))return send(res,400,{error:"choose a color"});
    hand.splice(idx,1);uno.discard.push(card);
    uno.currentColor=card.c==="w"?body.color:card.c;
    if(hand.length===0){unoEndRound(p);return send(res,200,{ok:true,roundEnd:true});}
    if(card.v==="skip")unoAdvance(2);
    else if(card.v==="rev"){if(players.length===2)unoAdvance(2);else{uno.dir*=-1;unoAdvance(1);}}
    else if(card.v==="draw2"){const nx=players[((uno.turnIdx+uno.dir)%players.length+players.length)%players.length];
      uno.hands.set(nx.id,(uno.hands.get(nx.id)||[]).concat(unoDrawCards(2)));unoAdvance(2);}
    else if(card.v==="wild4"){const nx=players[((uno.turnIdx+uno.dir)%players.length+players.length)%players.length];
      uno.hands.set(nx.id,(uno.hands.get(nx.id)||[]).concat(unoDrawCards(4)));unoAdvance(2);}
    else unoAdvance(1);
    return send(res,200,{ok:true});}
  if(pathname==="/api/unodraw"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="uno"||!uno||uno.sub!=="play")return send(res,400,{error:"no uno"});
    if(!players[uno.turnIdx]||players[uno.turnIdx].id!==p.id)return send(res,403,{error:"not your turn"});
    if(uno.drewIdx!=null)return send(res,400,{error:"already drew"});
    const hand=uno.hands.get(p.id)||[];const drawn=unoDrawCards(1);
    if(drawn.length){hand.push(drawn[0]);uno.drewIdx=hand.length-1;}
    else unoAdvance(1);
    return send(res,200,{ok:true,drewIdx:uno.drewIdx});}
  if(pathname==="/api/unopass"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="uno"||!uno||uno.sub!=="play")return send(res,400,{error:"no uno"});
    if(!players[uno.turnIdx]||players[uno.turnIdx].id!==p.id)return send(res,403,{error:"not your turn"});
    if(uno.drewIdx==null)return send(res,400,{error:"draw first"});
    unoAdvance(1);
    return send(res,200,{ok:true});}
  if(pathname==="/api/letter"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="hangman"||!hg||phase!=="board")return send(res,400,{error:"no hangman"});
    if(hg.solvedAt.has(p.id))return send(res,400,{error:"already solved"});
    const my=hg.tries.get(p.id)||{guessed:[],wrong:0};hg.tries.set(p.id,my);
    if(my.wrong>=6)return send(res,400,{error:"out"});
    const ch=normalize(String(body.letter||"")).replace(/[^ابتثجحخدذرزسشصضطظعغفقكلمنهويةؤئءآ]/g,"").charAt(0);
    if(!ch)return send(res,400,{error:"bad letter"});
    if(my.guessed.includes(ch))return send(res,200,{ok:true,dup:true});
    my.guessed.push(ch);
    if(!hg.word.includes(ch))my.wrong++;
    if(hg.word.split("").every(c=>my.guessed.includes(c)))hg.solvedAt.set(p.id,Date.now());
    if(players.every(x=>hg.solvedAt.has(x.id)||((hg.tries.get(x.id)||{}).wrong||0)>=6)){clearTimers();finishHangman();}
    return send(res,200,{ok:true,hit:hg.word.includes(ch)});}
  if(pathname==="/api/type"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(game!=="typerace"||!tr||phase!=="board")return send(res,400,{error:"no typerace"});
    if(tr.doneAt.has(p.id))return send(res,400,{error:"done"});
    const norm=x=>normalize(String(x||"")).toLowerCase().replace(/\s+/g," ").trim();
    const ok=norm(body.text)===norm(tr.sentence);
    if(ok){tr.doneAt.set(p.id,Date.now()-tr.startAt);
      if(players.every(x=>tr.doneAt.has(x.id))){clearTimers();finishTyperace();}}
    return send(res,200,{ok,ms:tr.doneAt.get(p.id)||null});}
  if(pathname==="/api/lobby"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(!hostId||hostId!==p.id)return send(res,403,{error:"host only"});
    backToLobby();return send(res,200,{ok:true});
  }
  if(pathname==="/api/reset"&&method==="POST"){
    const p=auth(body);if(!p)return send(res,403,{error:"unknown"});
    if(!hostId||hostId!==p.id)return send(res,403,{error:"host only"});
    backToLobby();players.forEach(x=>x.score=0);hostVotes.clear();gameVotes.clear();tallyHost();return send(res,200,{ok:true});
  }
return false;}
return {name:roomName,handleApi,info:()=>({players:players.length,phase})};
}

const rooms=new Map();let roomSeq=0;
function addRoom(name){const r=createRoom(name);r.id="room"+(++roomSeq)+"-"+crypto.randomBytes(3).toString("hex");rooms.set(r.id,r);return r;}
["غرفة الظلام","غرفة التحدي","غرفة العرق"].forEach(n=>{const r=createRoom(n);r.id="preset"+(++roomSeq);rooms.set(r.id,r);});
const server=http.createServer(async(req,res)=>{
  const url=new URL(req.url,"http://x");
  if(url.pathname==="/manifest.webmanifest"){res.writeHead(200,{"Content-Type":"application/manifest+json"});return res.end(fs.readFileSync(path.join(__dirname,"public","manifest.webmanifest")));}
  if(url.pathname==="/sw.js"){res.writeHead(200,{"Content-Type":"text/javascript"});return res.end(fs.readFileSync(path.join(__dirname,"public","sw.js")));}
  if(url.pathname==="/icon.png"){res.writeHead(200,{"Content-Type":"image/png"});return res.end(fs.readFileSync(path.join(__dirname,"public","icon.png")));}
  if(url.pathname==="/"||url.pathname==="/index.html"){res.writeHead(200,{"Content-Type":"text/html; charset=utf-8"});return res.end(fs.readFileSync(path.join(__dirname,"public","index.html")));}
  if(url.pathname.startsWith("/img/")){const fn=path.basename(url.pathname);const fp=path.join(__dirname,"public","img",fn);
    if(fs.existsSync(fp)){const ct=fn.endsWith(".png")?"image/png":fn.endsWith(".webp")?"image/webp":fn.endsWith(".svg")?"image/svg+xml":"image/jpeg";res.writeHead(200,{"Content-Type":ct,"Cache-Control":"public, max-age=604800, immutable"});return res.end(fs.readFileSync(fp));}
    res.writeHead(404);return res.end("no img");}
  if(!url.pathname.startsWith("/api/")){res.writeHead(404);return res.end("not found");}
  const body=req.method==="POST"?await readBody(req):{};
  if(url.pathname==="/api/rooms"&&req.method==="GET"){return send(res,200,{rooms:[...rooms.values()].map(r=>({id:r.id,name:r.name,players:r.info().players,phase:r.info().phase,max:MAX_PLAYERS}))});}
  if(url.pathname==="/api/rooms"&&req.method==="POST"){const name=String(body.name||"").trim().slice(0,30);if(!name)return send(res,400,{error:"room name required"});const r=addRoom(name);return send(res,200,{id:r.id,name:r.name});}
  const room=rooms.get(body.roomId||url.searchParams.get("roomId"));
  if(!room){res.writeHead(404);return res.end("no room");}
  const handled=await room.handleApi(url.pathname,req.method,body,url.searchParams,res);
  if(!handled){res.writeHead(404);res.end("not found");}
});
server.listen(PORT,()=>console.log("Games server on port "+PORT));
